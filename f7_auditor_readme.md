# f7-auditor: 7-State Relational Logic + $\mathbb{F}_7$ Constraint Pre-Processor

A lightweight, standard-library-only Python 3 pre-processor and diagnostic auditor for Boolean rule configurations and DIMACS `.cnf` files.

`f7-auditor` pairs a **7-state epistemic propagation algebra** (distinguishing `Pure Unknown`, `Plausible`, and `Contradictory` clashes) with **sparse linear elimination over the finite prime field $\mathbb{F}_7$** to detect Exact-1 cardinality collisions, extract gated disjunctive backbones, and emit plain-English causal conflict traces before handing residual clauses to a CDCL solver.

---

## Why $\mathbb{F}_7$ Instead of Pure $\mathbb{F}_2$ XOR?

Bitwise $\mathbb{F}_2$ Gaussian elimination (e.g., CryptoMiniSat) is strictly faster on pure binary XOR chains. However, $\mathbb{F}_2$ wraps modulo 2 ($1 + 1 + 1 \equiv 1 \pmod 2$ and $6 \equiv 4 \pmod 2$), making it blind to certain Exact-1 cardinality collisions.

Because $0 \le \sum_{i=1}^m T_{L_i} \le 6 < 7$, lifting Exact-1 cliques of size $2 \le m \le 6$ into $\mathbb{F}_7$ preserves exact integer sums without wrap-around while enabling:
1. **Masked-bridge detection** via a coupled degree-2 residual check $Q(a, e) \pmod 7$ even when a shared bridge variable resolves to `0` or `1`.
2. **Exact-1 parity separation** on instances like Bijective $\text{PHP}(6,4)$ where $6 \equiv 4 \pmod 2$ fools $\mathbb{F}_2$ but $6 \not\equiv 4 \pmod 7$ refutes immediately in $\mathbb{F}_7$.
3. **Human-readable conflict auditing** via 3-bit epistemic signatures `(t, f, u)` that flag local `State 5 (Contradictory)` clashes with full rule provenance.

---

## Architecture (5-Stage Fixpoint Pipeline)

1. **Stage 1 — Local 7-State Unit Propagation & Clause Shrinking:** Absorbs satisfied clauses, strips falsified literals (preserving causal dependencies), and halts on `State 5` (`t=1, f=1`) clashes with a causal trace.
2. **Stage 2 — Iterative Leaf Quarantine (2-Core Peeling):** Peels degree-1 hanging variables so underdetermined branches do not smear fractional residues into the algebraic core.
3. **Stage 3 — Automatic Exact-1 Clique Lifting & Gated Parity Extraction:** Automatically detects Exact-1 cliques ($2 \le m \le 6$) from raw CNF via $O(1)$ binary-clause indexing, and extracts bounded-gate complementary parity pairs ($|G| \le k_{\max}$) via $O(C)$ variable-set hash bucketing.
4. **Stage 4 — Sparse $\mathbb{F}_7$ RREF, Boolean Collapse & Masked-Bridge Check:** Runs sparse row-dictionary RREF modulo 7, checks $B(T_v) = T_v(T_v - 1) \pmod 7$ for non-Boolean ghost fixed points, and checks the coupled residual $Q(a, e) \pmod 7$ on `0`/`1` bridges.
5. **Stage 5 — Factored Disjunctive Backbone Extraction:** Substitutes RREF chains into gated equations, filters tautologies, and feeds forced disjunctive backbones back into Stage 1.

---

## Quick Start

Requires Python 3.8+ (standard library only, zero external dependencies).

```bash
# Run built-in feature-flag and masked-bridge diagnostic demos
python3 f7_auditor.py --demo

# Run the 100-config F_7 vs. F_2 synthetic benchmark
python3 f7_auditor.py --benchmark

# Audit a JSON rule configuration (pin, requires, mutex, exact_one, or, unless)
python3 f7_auditor.py config.json

# Audit a standard DIMACS .cnf file
python3 f7_auditor.py puzzle.cnf --kmax 3
```

---

## Empirical Results

### 100-Config Synthetic Benchmark (Raw CNF Auto-Lifted, `python3 f7_auditor.py --benchmark`)

| Config Family | Count | $\mathbb{F}_7$ Caught | $\mathbb{F}_2$ Caught |
| :--- | :---: | :---: | :---: |
| `exact1_unsat` (masked bridges + noise) | 30 | **30 / 30** | 0 / 30 |
| `gated_backbone` (1-gate & 2-gate loops) | 35 | **35 / 35** | 35 / 35 |
| `odd_cycle_unsat` (length 3 & 5 + leaves) | 20 | **20 / 20** | 20 / 20 |
| `sat_control` (false positives) | 15 | **0 / 15** | 0 / 15 |
| **Total Runtime (100 configs)** | — | **~42–45 ms** | **~39–41 ms** |

### Canonical DIMACS & Scale Stress Tests

| Instance | Vars / Clauses | $\mathbb{F}_7$ Result & Time | $\mathbb{F}_2$ Result & Time |
| :--- | :---: | :--- | :--- |
| Bijective `PHP(6,4)` (UNSAT) | 24 / 106 | **`UNSAT_LINEAR`** (`3.5 ms`) | `SIMPLIFIED` (`2.0 ms`) |
| SPL Parent-Gated Masked Bridge (UNSAT) | 6 / 15 | **`UNSAT_GHOST`** (`0.7 ms`) | `SIMPLIFIED` (`0.5 ms`) |
| FeatureIDE SPL 120-feat (SAT) | 120 / 271 | `SIMPLIFIED` (`8.9 ms`, 66 cliques lifted) | `SIMPLIFIED` (`177.8 ms`) |
| FeatureIDE SPL 120-feat (Clash) | 120 / 274 | **`UNSAT_STATE5`** (`1.4 ms`) | `UNSAT_PROP` (`1.4 ms`) |
| $4 \times 4$ Latin Square (SAT) | 64 / 336 | `SIMPLIFIED` (`6.3 ms`) | `SIMPLIFIED` (`9.0 ms`) |
| Enterprise Masked Bridge + Noise (500 vars) | 500 / 511 | **`UNSAT_GHOST`** (`11.3 ms`, 152 leaves peeled) | `SIMPLIFIED` (`11.2 ms`) |
| Random 3-SAT Phase Transition (500 vars) | 500 / 2,130 | `SIMPLIFIED` (`35.7 ms`) | `SIMPLIFIED` (`38.6 ms`) |

---

## Known Scope & Limitations

* **Not a general SAT solver:** Designed strictly as an explainable front-end pre-processor ahead of CDCL.
* **Inequality-only instances:** Standard `PHP(5,4)` and Graph 3-Coloring (`K4`, Grötzsch $M_4$) rely on At-Most-One inequalities rather than equalities; `f7_auditor` lifts vertex cliques cleanly and exits in ~1 ms without false positives.
* **Clause size cap ($m \le 6$):** Exact-1 lifting intentionally skips cliques of size $\ge 7$ (e.g., `8-Queens`) to prevent modulo-7 wrap-around.
* **Theoretical boundaries:** The framework sits squarely inside Polynomial Calculus / Nullstellensatz over $\mathbb{F}_7$ (blocked by algebrization for $P$ vs. $NP$) and does not attempt general PIT on irreducible cross-gate sums.

See [research_note_v9.md](./research_note_v9.md) for the full formal specification, Lagrange polynomials, case studies, and complexity-barrier analysis.