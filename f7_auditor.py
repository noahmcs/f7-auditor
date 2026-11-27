#!/usr/bin/env python3
"""
f7_auditor.py — Explainable 7-State Relational Logic + F_7 Config & CNF Auditor

Implements the 5-Stage Hybrid Pre-Processor:
  Stage 1: Local 7-State Unit Propagation & Absorptive Pruning (with Causal Tracing)
  Stage 2: Iterative Leaf Quarantine (2-Core Peeling)
  Stage 3: Automatic Exact-1 Clique Lifting (2 <= m <= 6) & Bounded-Gate Parity Extraction
  Stage 4: F_7 Gaussian Elimination, Boolean Collapse B(T_v) & Masked-Bridge Residual Q(a, e)
  Stage 5: Factored Disjunctive Backbone Extraction (bounded by k_max)

Supports:
  - JSON rule configs (pin, requires, mutex, exact_one, or, unless)
  - Standard DIMACS .cnf files
  - Built-in demo audits (--demo)
  - 100-config F_7 vs. F_2 synthetic benchmark (--benchmark)

Usage:
  python3 f7_auditor.py --demo
  python3 f7_auditor.py --benchmark
  python3 f7_auditor.py config.json
  python3 f7_auditor.py puzzle.cnf
"""

import argparse
import json
import random
import time
from dataclasses import dataclass, field
from itertools import combinations
from typing import Dict, List, Optional, Set, Tuple

# Multiplicative inverses in F_7
INV_F7 = {1: 1, 2: 4, 3: 5, 4: 2, 5: 3, 6: 6}

# 3-bit epistemic signatures (t, f, u) -> (state_code, label)
SIG_TO_STATE = {
    (1, 0, 0): (0, "Pure True"),
    (0, 1, 0): (1, "Pure False"),
    (0, 0, 1): (2, "Pure Unknown"),
    (1, 0, 1): (3, "Plausible"),
    (0, 1, 1): (4, "Doubtful"),
    (1, 1, 0): (5, "Contradictory"),
    (1, 1, 1): (6, "Open"),
}

Literal = Tuple[str, bool]  # (var_name, is_negated)


def neg_lit(lit: Literal) -> Literal:
    return (lit[0], not lit[1])


def is_tautology(lits) -> bool:
    s = set(lits)
    return any(neg_lit(l) in s for l in s)


def fmt_lit(lit: Literal) -> str:
    return f"NOT {lit[0]}" if lit[1] else lit[0]


def fmt_clause(lits: List[Literal]) -> str:
    return " OR ".join(fmt_lit(l) for l in lits)


@dataclass
class Clause:
    lits: List[Literal]
    rule_id: str
    desc: str
    active: bool = True
    falsified_deps: List[str] = field(default_factory=list)


@dataclass
class ParityEq:
    coeffs: Dict[str, int]
    rhs: int
    gates: Set[Literal] = field(default_factory=set)
    source_rules: Set[str] = field(default_factory=set)

    def normalize(self) -> "ParityEq":
        cleaned = {v: c % 7 for v, c in self.coeffs.items() if c % 7 != 0}
        return ParityEq(cleaned, self.rhs % 7, set(self.gates), set(self.source_rules))


@dataclass
class CausalStep:
    var: str
    value: bool
    reason: str
    dependencies: List[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Front-End 1: JSON Rule DSL Compiler -> Raw CNF Clauses with Provenance
# ---------------------------------------------------------------------------
def compile_config(cfg: dict) -> Tuple[List[str], List[Clause]]:
    variables: Set[str] = set(cfg.get("variables", []))
    clauses: List[Clause] = []

    for idx, rule in enumerate(cfg.get("rules", []), start=1):
        rid = rule.get("id", f"R{idx}")
        rtype = rule["type"]
        unless_lits: List[Literal] = [(u, False) for u in rule.get("unless", [])]
        for u in rule.get("unless", []):
            variables.add(u)

        if rtype == "pin":
            v, val = rule["var"], bool(rule["value"])
            variables.add(v)
            desc = f"[{rid}] Pin {v} = {val}"
            clauses.append(Clause([(v, not val)] + unless_lits, rid, desc))

        elif rtype == "requires":
            src, dst = rule["if"], rule["then"]
            variables.update([src, dst])
            desc = f"[{rid}] {src} requires {dst}"
            if unless_lits:
                desc += f" (unless {', '.join(rule['unless'])})"
            clauses.append(Clause([(src, True), (dst, False)] + unless_lits, rid, desc))

        elif rtype == "mutex":
            vs = rule["vars"]
            variables.update(vs)
            desc = f"[{rid}] Mutex({', '.join(vs)})"
            if unless_lits:
                desc += f" unless {', '.join(rule['unless'])}"
            for a, b in combinations(vs, 2):
                clauses.append(Clause([(a, True), (b, True)] + unless_lits, rid, desc))

        elif rtype == "exact_one":
            vs = rule["vars"]
            variables.update(vs)
            desc = f"[{rid}] Exact-1({', '.join(vs)})"
            if unless_lits:
                desc += f" unless {', '.join(rule['unless'])}"
            clauses.append(Clause([(v, False) for v in vs] + unless_lits, rid, desc))
            for a, b in combinations(vs, 2):
                clauses.append(Clause([(a, True), (b, True)] + unless_lits, rid, desc))

        elif rtype == "or":
            vs = rule["vars"]
            variables.update(vs)
            desc = f"[{rid}] At least one of ({', '.join(vs)})"
            clauses.append(Clause([(v, False) for v in vs] + unless_lits, rid, desc))

        else:
            raise ValueError(f"Unknown rule type '{rtype}' in {rid}")

    return sorted(variables), clauses


# ---------------------------------------------------------------------------
# Front-End 2: Standard DIMACS .cnf Parser
# ---------------------------------------------------------------------------
def parse_dimacs_cnf(filepath: str) -> Tuple[str, List[str], List[Clause]]:
    variables: Set[str] = set()
    clauses: List[Clause] = []
    current_lits: List[Literal] = []
    clause_idx = 1

    with open(filepath, "r", encoding="utf-8") as f:
        for raw_line in f:
            line = raw_line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("%"):  # SATLIB end-of-instance marker
                break
            if line.startswith("p"):
                parts = line.split()
                if len(parts) >= 4 and parts[1] == "cnf":
                    num_vars = int(parts[2])
                    for i in range(1, num_vars + 1):
                        variables.add(f"x{i}")
                continue

            for token in line.split():
                val = int(token)
                if val == 0:
                    if current_lits:
                        rid = f"C{clause_idx}"
                        desc = f"[{rid}] ({fmt_clause(current_lits)})"
                        clauses.append(Clause(current_lits, rid, desc))
                        clause_idx += 1
                        current_lits = []
                else:
                    var_name = f"x{abs(val)}"
                    variables.add(var_name)
                    current_lits.append((var_name, val < 0))

    if current_lits:
        rid = f"C{clause_idx}"
        desc = f"[{rid}] ({fmt_clause(current_lits)})"
        clauses.append(Clause(current_lits, rid, desc))

    sorted_vars = sorted(
        variables, key=lambda v: (0, int(v[1:])) if v.startswith("x") and v[1:].isdigit() else (1, v)
    )
    return filepath, sorted_vars, clauses


# ---------------------------------------------------------------------------
# Stage 1: Local 7-State Unit Propagation & Absorptive Pruning
# ---------------------------------------------------------------------------
def eval_literal(sig: Tuple[int, int, int], neg: bool) -> Tuple[int, int, int]:
    t, f, u = sig
    return (f, t, u) if neg else (t, f, u)


def stage1_unit_propagate(
    clauses: List[Clause],
    sigs: Dict[str, Tuple[int, int, int]],
    reasons: Dict[str, List[CausalStep]],
) -> Optional[Tuple[str, List[CausalStep]]]:
    """Returns (clashing_var, causal_steps) on State 5 clash, else None."""
    changed = True
    while changed:
        changed = False
        for c in clauses:
            if not c.active:
                continue
            open_lits: List[Literal] = []
            falsified_vars: List[str] = []

            for lit in c.lits:
                lsig = eval_literal(sigs[lit[0]], lit[1])
                if lsig == (1, 0, 0):  # Pure True (0) absorbs the OR-clause
                    c.active = False
                    break
                if lsig == (0, 1, 0):  # Pure False (1)
                    falsified_vars.append(lit[0])
                else:
                    open_lits.append(lit)

            if not c.active:
                continue

            if falsified_vars:
                for fv in falsified_vars:
                    if fv not in c.falsified_deps:
                        c.falsified_deps.append(fv)

            if len(open_lits) == 0:
                target, is_neg = c.lits[0]
                req_val = not is_neg
                deps = [v for v in c.falsified_deps if v != target]
                step = CausalStep(target, req_val, c.desc, deps)
                reasons.setdefault(target, []).append(step)
                sigs[target] = (1, 1, 0)  # State 5: Contradictory
                return (target, reasons[target])

            if len(open_lits) < len(c.lits):
                c.lits = open_lits

            if len(open_lits) == 1:
                var, is_neg = open_lits[0]
                req_val = not is_neg
                req_sig = (1, 0, 0) if req_val else (0, 1, 0)

                if sigs[var] != req_sig:
                    deps = [v for v in c.falsified_deps if v != var]
                    step = CausalStep(var, req_val, c.desc, deps)
                    reasons.setdefault(var, []).append(step)

                    if sigs[var] == (0, 0, 1):
                        sigs[var] = req_sig
                    else:
                        t1, f1, u1 = sigs[var]
                        t2, f2, u2 = req_sig
                        sigs[var] = (t1 | t2, f1 | f2, u1 | u2)

                    if sigs[var][0] == 1 and sigs[var][1] == 1:
                        return (var, reasons[var])
                    changed = True
    return None


# ---------------------------------------------------------------------------
# Stage 2: Iterative Leaf Quarantine (2-Core Peeling)
# ---------------------------------------------------------------------------
def stage2_peel_leaves(clauses: List[Clause]) -> Tuple[List[str], List[Clause]]:
    active = [c for c in clauses if c.active]
    quarantined: List[str] = []

    while True:
        deg: Dict[str, int] = {}
        for c in active:
            for var, _ in set(c.lits):
                deg[var] = deg.get(var, 0) + 1
        leaves = [v for v, d in deg.items() if d == 1]
        if not leaves:
            break
        leaf_set = set(leaves)
        quarantined.extend(leaves)
        active = [c for c in active if not any(v in leaf_set for v, _ in c.lits)]

    return quarantined, active


# ---------------------------------------------------------------------------
# Stage 3: Automatic Exact-1 Clique Lifting + Bounded-Gate Parity Extraction
# ---------------------------------------------------------------------------
def lift_exact1_to_f7(
    lits: List[Literal], gates: Set[Literal], rules: Set[str]
) -> Optional[ParityEq]:
    coeffs: Dict[str, int] = {}
    rhs = 1
    for var, is_neg in lits:
        if is_neg:
            coeffs[var] = (coeffs.get(var, 0) - 1) % 7
            rhs = (rhs - 1) % 7
        else:
            coeffs[var] = (coeffs.get(var, 0) + 1) % 7
    eq = ParityEq(coeffs, rhs, gates, rules).normalize()
    return eq if eq.coeffs else None


def stage3_extract_parity(
    core_clauses: List[Clause], k_max: int, max_exact1_size: int = 6
) -> Tuple[List[ParityEq], List[ParityEq]]:
    ungated: List[ParityEq] = []
    gated: List[ParityEq] = []
    seen = set()

    def register(eq: Optional[ParityEq]):
        if eq is None:
            return
        key = (tuple(sorted(eq.coeffs.items())), eq.rhs, tuple(sorted(eq.gates)))
        if key not in seen:
            seen.add(key)
            (ungated if not eq.gates else gated).append(eq)

    # Pass A: Index binary clauses -> rule_id
    binary_map: Dict[frozenset, str] = {}
    for c in core_clauses:
        u = frozenset(c.lits)
        if len(u) == 2:
            binary_map[u] = c.rule_id

    # Pass B: Automatic Exact-1 Clique Detection (2 <= m <= 6)
    for c in core_clauses:
        unique_lits = list(dict.fromkeys(c.lits))
        m = len(unique_lits)
        if not (2 <= m <= max_exact1_size) or len({v for v, _ in unique_lits}) != m:
            continue
        pair_keys = [frozenset((neg_lit(a), neg_lit(b))) for a, b in combinations(unique_lits, 2)]
        if all(pk in binary_map for pk in pair_keys):
            src_rules = {c.rule_id} | {binary_map[pk] for pk in pair_keys}
            register(lift_exact1_to_f7(unique_lits, set(), src_rules))

    # Pass C: Bounded-Gate Complementary Parity Pairs via O(C) Variable-Set Bucketing
    # Two clauses forming {L1, L2, G} and {~L1, ~L2, G} must share the exact same variable set
    # and have size between 2 and k_max + 2.
    var_buckets: Dict[frozenset, List[Tuple[Set[Literal], str]]] = {}
    max_clause_len = k_max + 2
    for c in core_clauses:
        s = set(c.lits)
        if 2 <= len(s) <= max_clause_len:
            vset = frozenset(v for v, _ in s)
            if len(vset) == len(s):  # skip tautologies
                var_buckets.setdefault(vset, []).append((s, c.rule_id))

    for bucket in var_buckets.values():
        b_len = len(bucket)
        if b_len < 2:
            continue
        for i in range(b_len):
            s1, r1 = bucket[i]
            for j in range(i + 1, b_len):
                s2, r2 = bucket[j]
                shared_gates = s1 & s2
                diff1 = list(s1 - shared_gates)
                if len(diff1) == 2 and len(shared_gates) <= k_max:
                    diff2 = s2 - shared_gates
                    if diff2 == {neg_lit(diff1[0]), neg_lit(diff1[1])}:
                        register(lift_exact1_to_f7(diff1, shared_gates, {r1, r2}))

    return ungated, gated


# ---------------------------------------------------------------------------
# Stage 4: F_7 Gaussian Elimination, Boolean Collapse & Masked-Bridge Check
# ---------------------------------------------------------------------------
def rref_mod7(eqs: List[ParityEq]) -> Tuple[List[ParityEq], bool]:
    """Sparse row-dictionary RREF over F_7 (skips zero entries)."""
    if not eqs:
        return [], True

    # Each row is [coeffs_dict, rhs, source_rules_set]
    rows: List[List] = []
    for eq in eqs:
        cdict = {v: c % 7 for v, c in eq.coeffs.items() if c % 7 != 0}
        rows.append([cdict, eq.rhs % 7, set(eq.source_rules)])

    vars_list = sorted({v for eq in eqs for v in eq.coeffs})
    pivot_row = 0
    num_rows = len(rows)

    for var in vars_list:
        if pivot_row >= num_rows:
            break
        # Find pivot row with non-zero entry for var
        piv = None
        for i in range(pivot_row, num_rows):
            if var in rows[i][0]:
                piv = i
                break
        if piv is None:
            continue

        rows[pivot_row], rows[piv] = rows[piv], rows[pivot_row]
        p_coeffs, p_rhs, p_rules = rows[pivot_row]

        # Scale pivot row so p_coeffs[var] == 1
        inv = INV_F7[p_coeffs[var]]
        if inv != 1:
            p_coeffs = {k: (v * inv) % 7 for k, v in p_coeffs.items()}
            p_rhs = (p_rhs * inv) % 7
            rows[pivot_row][0] = p_coeffs
            rows[pivot_row][1] = p_rhs

        # Eliminate var from all other rows that contain it
        for i in range(num_rows):
            if i == pivot_row:
                continue
            r_coeffs = rows[i][0]
            factor = r_coeffs.get(var)
            if factor is None:
                continue
            for k, pv in p_coeffs.items():
                nv = (r_coeffs.get(k, 0) - factor * pv) % 7
                if nv == 0:
                    r_coeffs.pop(k, None)
                else:
                    r_coeffs[k] = nv
            rows[i][1] = (rows[i][1] - factor * p_rhs) % 7
            rows[i][2] |= p_rules

        pivot_row += 1

    reduced = []
    for cdict, rhs, rset in rows:
        if not cdict and rhs != 0:
            return [], False
        if cdict:
            reduced.append(ParityEq(cdict, rhs, set(), rset))
    return reduced, True


def stage4_solve_and_collapse(ungated_eqs: List[ParityEq]):
    rref_eqs, consistent = rref_mod7(ungated_eqs)
    if not consistent:
        return "UNSAT_LINEAR", [], {}, ["Direct linear contradiction (0 = 1 mod 7)"]

    determined: Dict[str, int] = {}
    det_rules: Dict[str, Set[str]] = {}
    for eq in rref_eqs:
        if len(eq.coeffs) == 1:
            v, c = next(iter(eq.coeffs.items()))
            determined[v] = (eq.rhs * INV_F7[c]) % 7
            det_rules[v] = eq.source_rules

    notes = []
    for e, Te in determined.items():
        if Te in (0, 1):
            for eq in ungated_eqs:
                if e in eq.coeffs:
                    for a in eq.coeffs:
                        if a != e and a in determined:
                            Ta = determined[a]
                            Q = (Ta * (Ta - 1) + Te * (Te - 1) + Te * (2 * Ta - 1)) % 7
                            if Q != 0:
                                involved = sorted(det_rules[e] | det_rules[a])
                                notes.append(
                                    f"Masked bridge on '{e}' (T_{e}={Te}, B({Te})=0) caught via "
                                    f"coupled residual Q({a},{e})={Q} mod 7 from rules {involved}."
                                )

    ghosts = []
    for v, Tv in determined.items():
        b_val = (Tv * (Tv - 1)) % 7
        if b_val != 0:
            ghosts.append(f"{v}={Tv} -> B({Tv})={b_val} mod 7 (rules {sorted(det_rules[v])})")

    if ghosts:
        notes.insert(0, "Frustrated cycle ghost collapse failed: " + "; ".join(ghosts))
        return "UNSAT_GHOST", rref_eqs, determined, notes

    return "OK", rref_eqs, determined, notes


# ---------------------------------------------------------------------------
# Stage 5: Factored Disjunctive Backbone Extraction with Rule Provenance
# ---------------------------------------------------------------------------
def substitute_rref(eq: ParityEq, rref_eqs: List[ParityEq]) -> ParityEq:
    coeffs = dict(eq.coeffs)
    rhs = eq.rhs
    rules = set(eq.source_rules)
    for req in rref_eqs:
        pivot = next(iter(req.coeffs))
        if pivot in coeffs:
            factor = coeffs.pop(pivot)
            rhs = (rhs - factor * req.rhs) % 7
            rules |= req.source_rules
            for v, c in req.coeffs.items():
                if v != pivot:
                    coeffs[v] = (coeffs.get(v, 0) - factor * c) % 7
    return ParityEq(coeffs, rhs, eq.gates, rules).normalize()


def check_ghost_backbone(eq: ParityEq) -> Optional[Tuple[List[Literal], Set[str]]]:
    if len(eq.coeffs) == 1 and eq.gates and not is_tautology(eq.gates):
        v, c = next(iter(eq.coeffs.items()))
        Tv = (eq.rhs * INV_F7[c]) % 7
        if (Tv * (Tv - 1)) % 7 != 0:
            return (sorted(eq.gates), eq.source_rules)
    return None


def stage5_extract_backbones(
    rref_eqs: List[ParityEq], gated_eqs: List[ParityEq], k_max: int
) -> List[Tuple[List[Literal], Set[str]]]:
    reduced = [substitute_rref(eq, rref_eqs) for eq in gated_eqs]
    learned: List[Tuple[List[Literal], Set[str]]] = []
    seen = set()

    for eq in reduced:
        res = check_ghost_backbone(eq)
        if res and tuple(res[0]) not in seen:
            seen.add(tuple(res[0]))
            learned.append(res)

    for i in range(len(reduced)):
        for j in range(i + 1, len(reduced)):
            e1, e2 = reduced[i], reduced[j]
            combined_gates = e1.gates | e2.gates
            if len(combined_gates) > k_max or is_tautology(combined_gates):
                continue
            for v in set(e1.coeffs) & set(e2.coeffs):
                c1, c2 = e1.coeffs[v], e2.coeffs[v]
                new_coeffs = {}
                for k in set(e1.coeffs) | set(e2.coeffs):
                    val = (c2 * e1.coeffs.get(k, 0) - c1 * e2.coeffs.get(k, 0)) % 7
                    if val != 0:
                        new_coeffs[k] = val
                new_rhs = (c2 * e1.rhs - c1 * e2.rhs) % 7
                comb = ParityEq(
                    new_coeffs, new_rhs, combined_gates, e1.source_rules | e2.source_rules
                ).normalize()
                res = check_ghost_backbone(comb)
                if res and tuple(res[0]) not in seen:
                    seen.add(tuple(res[0]))
                    learned.append(res)
    return learned


# ---------------------------------------------------------------------------
# Core Engine Runner & Causal Trace Printer
# ---------------------------------------------------------------------------
def run_f7_engine(variables: List[str], raw_clauses: List[Clause], k_max: int = 3):
    clauses = [Clause(list(c.lits), c.rule_id, c.desc, True) for c in raw_clauses]
    sigs = {v: (0, 0, 1) for v in variables}
    reasons: Dict[str, List[CausalStep]] = {}
    learned_backbones: List[Tuple[List[Literal], Set[str]]] = []
    quarantined_all: List[str] = []
    notes_all: List[str] = []

    for _ in range(10):
        clash = stage1_unit_propagate(clauses, sigs, reasons)
        if clash is not None:
            return "UNSAT_STATE5", sigs, reasons, quarantined_all, learned_backbones, [clash[0]]

        quarantined, core_clauses = stage2_peel_leaves(clauses)
        quarantined_all = quarantined

        ungated, gated = stage3_extract_parity(core_clauses, k_max)
        status, rref_eqs, _, notes = stage4_solve_and_collapse(ungated)
        notes_all.extend(notes)
        if status != "OK":
            return status, sigs, reasons, quarantined_all, learned_backbones, notes_all

        new_bbs = stage5_extract_backbones(rref_eqs, gated, k_max)
        existing = {tuple(sorted(c.lits)) for c in clauses}
        added = False
        for bb_lits, src_rules in new_bbs:
            if tuple(bb_lits) not in existing:
                desc = (
                    f"[F_7 Backbone] Rules {sorted(src_rules)} form a gated odd loop "
                    f"-> forced ({fmt_clause(bb_lits)})"
                )
                clauses.append(Clause(bb_lits, "F7_BB", desc))
                learned_backbones.append((bb_lits, src_rules))
                added = True
        if not added:
            break

    return "SIMPLIFIED", sigs, reasons, quarantined_all, learned_backbones, notes_all


def print_causal_trace(var: str, reasons: Dict[str, List[CausalStep]], indent: int = 2, visited=None):
    if visited is None:
        visited = set()
    if var in visited:
        return
    visited.add(var)
    for step in reasons.get(var, []):
        pad = " " * indent
        print(f"{pad}-> {step.var} = {step.value}  because: {step.reason}")
        for dep in step.dependencies:
            print_causal_trace(dep, reasons, indent + 4, visited)


def audit_cnf(title: str, variables: List[str], clauses: List[Clause], k_max: int = 3):
    print(f"\n==================== AUDIT: {title} ====================")
    print(f"Loaded {len(variables)} variables, {len(clauses)} clauses (k_max={k_max})")

    status, sigs, reasons, quarantined, backbones, notes = run_f7_engine(variables, clauses, k_max)

    if status == "UNSAT_STATE5":
        clash_var = notes[0]
        print(f"RESULT: UNSAT — Local State 5 (Contradictory) Clash on '{clash_var}'")
        print("\nPlain-English Causal Trace:")
        print_causal_trace(clash_var, reasons)
        return

    if status.startswith("UNSAT"):
        print(f"RESULT: {status} — Global F_7 Frustrated Cycle Detected")
        for n in notes:
            print(f"  * {n}")
        return

    print("RESULT: SIMPLIFIED (No contradictions detected)")
    if quarantined:
        print(f"  Quarantined Leaves (2-Core Peeled): {len(quarantined)} vars {quarantined[:10]}")
    if backbones:
        print(f"  Extracted F_7 Backbones ({len(backbones)}):")
        for bb_lits, src_rules in backbones:
            print(f"    * ({fmt_clause(bb_lits)})  <- from rules {sorted(src_rules)}")
    decided = [v for v in variables if SIG_TO_STATE[sigs[v]][0] != 2]
    print(f"  Deduced Variables: {len(decided)} / {len(variables)}")
    for v in decided[:20]:
        code, label = SIG_TO_STATE[sigs[v]]
        print(f"    * {v}: State {code} ({label})")
        print_causal_trace(v, reasons, indent=8)
    if len(decided) > 20:
        print(f"    ... ({len(decided) - 20} more deduced variables)")


def audit_config(cfg: dict, k_max: int = 3):
    title = cfg.get("name", "Untitled Config")
    variables, clauses = compile_config(cfg)
    audit_cnf(title, variables, clauses, k_max=k_max)


# ---------------------------------------------------------------------------
# Fair F_2 XOR Baseline & 100-Config Synthetic Benchmark (--benchmark)
# ---------------------------------------------------------------------------
def rref_mod2(eqs: List[ParityEq]) -> Tuple[List[ParityEq], bool]:
    if not eqs:
        return [], True
    vars_list = sorted({v for eq in eqs for v in eq.coeffs})
    idx = {v: i for i, v in enumerate(vars_list)}
    m = len(vars_list)

    rows = []
    for eq in eqs:
        row = [0] * (m + 1)
        for v, c in eq.coeffs.items():
            row[idx[v]] = c % 2
        row[m] = eq.rhs % 2
        rows.append(row)

    r = 0
    for col in range(m):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] == 1), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] == 1:
                rows[i] = [rows[i][k] ^ rows[r][k] for k in range(m + 1)]
        r += 1

    reduced = []
    for row in rows:
        coeffs = {vars_list[c]: 1 for c in range(m) if row[c] == 1}
        rhs = row[m]
        if not coeffs and rhs == 1:
            return [], False
        if coeffs:
            reduced.append(ParityEq(coeffs, rhs))
    return reduced, True


def substitute_rref_mod2(eq: ParityEq, rref_eqs: List[ParityEq]) -> ParityEq:
    coeffs = {v: c % 2 for v, c in eq.coeffs.items() if c % 2 != 0}
    rhs = eq.rhs % 2
    for req in rref_eqs:
        pivot = next(iter(req.coeffs))
        if pivot in coeffs:
            coeffs.pop(pivot)
            rhs ^= req.rhs
            for v in req.coeffs:
                if v != pivot:
                    if v in coeffs:
                        coeffs.pop(v)
                    else:
                        coeffs[v] = 1
    return ParityEq(coeffs, rhs, set(eq.gates))


def run_f2_baseline(variables: List[str], raw_clauses: List[Clause], k_max: int = 3):
    clauses = [Clause(list(c.lits), c.rule_id, c.desc, True) for c in raw_clauses]
    sigs = {v: (0, 0, 1) for v in variables}
    reasons: Dict[str, List[CausalStep]] = {}
    learned_backbones: List[List[Literal]] = []

    for _ in range(10):
        if stage1_unit_propagate(clauses, sigs, reasons) is not None:
            return "UNSAT_PROP", learned_backbones

        _, core_clauses = stage2_peel_leaves(clauses)
        ungated, gated = stage3_extract_parity(core_clauses, k_max)

        rref_eqs, consistent = rref_mod2(ungated)
        if not consistent:
            return "UNSAT_F2", learned_backbones

        reduced = [substitute_rref_mod2(eq, rref_eqs) for eq in gated]
        new_bbs: List[List[Literal]] = []
        seen = set()

        for eq in reduced:
            if not eq.coeffs and eq.rhs == 1 and eq.gates and not is_tautology(eq.gates):
                bb = sorted(eq.gates)
                if tuple(bb) not in seen:
                    seen.add(tuple(bb))
                    new_bbs.append(bb)

        for i in range(len(reduced)):
            for j in range(i + 1, len(reduced)):
                e1, e2 = reduced[i], reduced[j]
                combined_gates = e1.gates | e2.gates
                if len(combined_gates) > k_max or is_tautology(combined_gates):
                    continue
                if e1.coeffs == e2.coeffs and (e1.rhs ^ e2.rhs) == 1:
                    bb = sorted(combined_gates)
                    if tuple(bb) not in seen:
                        seen.add(tuple(bb))
                        new_bbs.append(bb)

        existing = {tuple(sorted(c.lits)) for c in clauses}
        added = False
        for bb in new_bbs:
            if tuple(bb) not in existing:
                clauses.append(Clause(bb, "F2_BB", "F_2 Backbone"))
                learned_backbones.append(bb)
                added = True
        if not added:
            break

    return "SIMPLIFIED", learned_backbones


def run_benchmark(n_total: int = 100, seed: int = 42):
    rng = random.Random(seed)
    suite = []

    def add_noise(cfg_rules: list, core_vars: List[str]):
        for i in range(4):
            leaf = f"leaf_{i}"
            anchor = rng.choice(core_vars)
            cfg_rules.append({"id": f"N_leaf_{i}", "type": "requires", "if": leaf, "then": anchor})
        for i in range(3):
            sample = rng.sample(core_vars, min(2, len(core_vars))) + [f"noise_{i}"]
            cfg_rules.append({"id": f"N_or_{i}", "type": "or", "vars": sample})

    for idx in range(n_total):
        if idx < 30:
            family = "exact1_unsat"
            rules = [
                {"id": "V1", "type": "exact_one", "vars": ["a", "b"]},
                {"id": "V4", "type": "exact_one", "vars": ["c", "d"]},
                {"id": "V2", "type": "exact_one", "vars": ["a", "c", "e"]},
                {"id": "V3", "type": "exact_one", "vars": ["b", "d", "e"]},
                {"id": "V5", "type": "exact_one", "vars": ["a", "d"]},
            ]
            add_noise(rules, ["a", "b", "c", "d", "e"])
        elif idx < 65:
            family = "gated_backbone"
            if rng.choice([True, False]):
                rules = [
                    {"id": "E1", "type": "exact_one", "vars": ["x", "y"]},
                    {"id": "E2", "type": "exact_one", "vars": ["y", "z"], "unless": ["w1"]},
                    {"id": "E3", "type": "exact_one", "vars": ["x", "z"], "unless": ["w2"]},
                ]
                add_noise(rules, ["x", "y", "z", "w1", "w2"])
            else:
                rules = [
                    {"id": "E1", "type": "exact_one", "vars": ["x", "y"]},
                    {"id": "E2", "type": "exact_one", "vars": ["y", "z"]},
                    {"id": "E3", "type": "exact_one", "vars": ["x", "z"], "unless": ["w1"]},
                ]
                add_noise(rules, ["x", "y", "z", "w1"])
        elif idx < 85:
            family = "odd_cycle_unsat"
            k = rng.choice([3, 5])
            vs = [f"v{i}" for i in range(k)]
            rules = [
                {"id": f"C{i}", "type": "exact_one", "vars": [vs[i], vs[(i + 1) % k]]}
                for i in range(k)
            ]
            add_noise(rules, vs)
        else:
            family = "sat_control"
            rules = [
                {"id": "S1", "type": "exact_one", "vars": ["p", "q"]},
                {"id": "S2", "type": "exact_one", "vars": ["q", "r"]},
                {"id": "S3", "type": "exact_one", "vars": ["p", "r", "s"]},
            ]
            add_noise(rules, ["p", "q", "r", "s"])

        variables, clauses = compile_config({"rules": rules})
        suite.append((family, variables, clauses))

    stats = {
        "f7": {"unsat": 0, "backbones": 0, "false_pos": 0, "time_ms": 0.0},
        "f2": {"unsat": 0, "backbones": 0, "false_pos": 0, "time_ms": 0.0},
    }
    by_family = {}

    for family, variables, clauses in suite:
        by_family.setdefault(family, {"n": 0, "f7_hit": 0, "f2_hit": 0})
        by_family[family]["n"] += 1

        t0 = time.perf_counter()
        s7, _, _, _, bb7, _ = run_f7_engine(variables, clauses)
        stats["f7"]["time_ms"] += (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        s2, bb2 = run_f2_baseline(variables, clauses)
        stats["f2"]["time_ms"] += (time.perf_counter() - t0) * 1000

        u7, u2 = s7.startswith("UNSAT"), s2.startswith("UNSAT")

        if family == "sat_control":
            stats["f7"]["false_pos"] += int(u7)
            stats["f2"]["false_pos"] += int(u2)
        elif family in ("exact1_unsat", "odd_cycle_unsat"):
            stats["f7"]["unsat"] += int(u7)
            stats["f2"]["unsat"] += int(u2)
            by_family[family]["f7_hit"] += int(u7)
            by_family[family]["f2_hit"] += int(u2)
        elif family == "gated_backbone":
            stats["f7"]["backbones"] += int(bool(bb7))
            stats["f2"]["backbones"] += int(bool(bb2))
            by_family[family]["f7_hit"] += int(bool(bb7))
            by_family[family]["f2_hit"] += int(bool(bb2))

    print("\n=== 100-Config Synthetic Benchmark (Raw CNF Auto-Lifted): F_7 vs. F_2 ===")
    print(f"{'Family':<18} {'Count':>5} {'F_7 Caught':>12} {'F_2 Caught':>12}")
    print("-" * 50)
    for fam, d in by_family.items():
        print(f"{fam:<18} {d['n']:>5} {d['f7_hit']:>12} {d['f2_hit']:>12}")
    print("-" * 50)
    print(f"Total UNSAT Caught:     F_7 = {stats['f7']['unsat']}/50 | F_2 = {stats['f2']['unsat']}/50")
    print(f"Total Backbones Found:  F_7 = {stats['f7']['backbones']}/35 | F_2 = {stats['f2']['backbones']}/35")
    print(f"False Positives (SAT):  F_7 = {stats['f7']['false_pos']}/15 | F_2 = {stats['f2']['false_pos']}/15")
    print(f"Total Runtime (100x):   F_7 = {stats['f7']['time_ms']:.2f} ms | F_2 = {stats['f2']['time_ms']:.2f} ms")


# ---------------------------------------------------------------------------
# Built-in Demo Configurations
# ---------------------------------------------------------------------------
DEMO_CONFIGS = [
    {
        "name": "10-Rule Feature-Flag Audit (Clean — Extracts Forced Fallback & AuditLog)",
        "rules": [
            {"id": "R1", "type": "pin", "var": "Auth", "value": True},
            {"id": "R2", "type": "or", "vars": ["Auth", "Cache"]},
            {"id": "R3", "type": "requires", "if": "Theme", "then": "Cache"},
            {"id": "R4-5", "type": "exact_one", "vars": ["Cache", "Queue"]},
            {"id": "R6-7", "type": "exact_one", "vars": ["Queue", "Sync"]},
            {"id": "R8-9", "type": "exact_one", "vars": ["Cache", "Sync"], "unless": ["Fallback"]},
            {"id": "R10", "type": "requires", "if": "Fallback", "then": "AuditLog"},
        ],
    },
    {
        "name": "10-Rule Feature-Flag Audit (AuditLog Pinned False -> State 5 Clash)",
        "rules": [
            {"id": "R1", "type": "pin", "var": "Auth", "value": True},
            {"id": "R2", "type": "or", "vars": ["Auth", "Cache"]},
            {"id": "R3", "type": "requires", "if": "Theme", "then": "Cache"},
            {"id": "R4-5", "type": "exact_one", "vars": ["Cache", "Queue"]},
            {"id": "R6-7", "type": "exact_one", "vars": ["Queue", "Sync"]},
            {"id": "R8-9", "type": "exact_one", "vars": ["Cache", "Sync"], "unless": ["Fallback"]},
            {"id": "R10", "type": "requires", "if": "Fallback", "then": "AuditLog"},
            {"id": "R11", "type": "pin", "var": "AuditLog", "value": False},
        ],
    },
    {
        "name": "Case Study G: Exact-1 Masked-Bridge Config (Auto-Lifted from Raw CNF)",
        "rules": [
            {"id": "V1", "type": "exact_one", "vars": ["a", "b"]},
            {"id": "V4", "type": "exact_one", "vars": ["c", "d"]},
            {"id": "V2", "type": "exact_one", "vars": ["a", "c", "e"]},
            {"id": "V3", "type": "exact_one", "vars": ["b", "d", "e"]},
            {"id": "V5", "type": "exact_one", "vars": ["a", "d"]},
        ],
    },
]


def main():
    parser = argparse.ArgumentParser(description="7-State + F_7 Rule & DIMACS CNF Auditor")
    parser.add_argument("input_file", nargs="?", help="Path to .json rule config or .cnf DIMACS file")
    parser.add_argument("--demo", action="store_true", help="Run built-in demo audits")
    parser.add_argument("--benchmark", action="store_true", help="Run 100-config F_7 vs F_2 benchmark")
    parser.add_argument("--kmax", type=int, default=3, help="Max gate size for Stage 3/5 (default: 3)")
    args = parser.parse_args()

    if args.benchmark:
        run_benchmark()
    elif args.demo or not args.input_file:
        for cfg in DEMO_CONFIGS:
            audit_config(cfg, k_max=args.kmax)
    elif args.input_file.lower().endswith(".cnf"):
        title, variables, clauses = parse_dimacs_cnf(args.input_file)
        audit_cnf(title, variables, clauses, k_max=args.kmax)
    else:
        with open(args.input_file, "r", encoding="utf-8") as f:
            audit_config(json.load(f), k_max=args.kmax)


if __name__ == "__main__":
    main()
