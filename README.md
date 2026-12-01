# BB(6) Symbolic & Algebraic Verification Pipeline

A hybrid **C++20** and **Python/Z3** formal verification pipeline for 6-state, 2-symbol Busy Beaver ($BB(6)$) Turing machines. The framework pairs a high-throughput algebraic Run-Length Encoded (RLE) macro-simulator with a Poincaré-section symbolic rule extractor and SMT inductive prover.

---

## System Architecture

```text
  [ BB(6) TNF Search Space ]
              │
              ▼
  ┌────────────────────────┐
  │  tnf_hunter (C++20)    │ ──► HALT / NONHALT_PROVEN (95.5% resolved)
  │  RLE + Affine Folding  │ ──► Plain-Tape Differential Audit (0 violations)
  └───────────┬────────────┘
              │ exports holdouts (outputs/bb6_holdouts.txt)
              ▼
  ┌────────────────────────┐
  │  batch_verify.py       │ ──► Multi-core ThreadPoolExecutor orchestration
  └───────────┬────────────┘
              │
              ▼
  ┌────────────────────────┐     ┌─────────────────────────────┐
  │  cegis_verifier.py     │ ──► │ Z3 SMT Solver (unsat VCs)   │
  │  Poincaré Rule Synth   │ ──► │ Big-Int Step Runner (10^5k) │
  └────────────────────────┘     └─────────────────────────────┘
```

1. **Stage 1 & 2 — Algebraic Folding & TNF Sweep (`rle_engine.cpp`, `tnf_hunter.cpp`):**
   - Encodes contiguous and period-2 alternating tape segments (`0^k`, `1^k`, `(01)^k`, `(10)^k`) as algebraic macro-symbols.
   - Folds affine recurrence loops in $O(1)$ macro-steps, achieving $>200\times$ step compression on complex holdouts and $>2.3 \times 10^5\times$ on *Antihydra*.
   - Sweeps the Tree Normal Form (TNF) space at **12,000–19,500 machines/sec** (single-threaded) and exports unresolved holdouts to `outputs/bb6_holdouts.txt`.

2. **Stage 3 — Inductive Rule Synthesis & Z3 Prover (`cegis_verifier.py`):**
   - Extracts Poincaré-section recurrence templates from right-frontier boundary events (`outputs/traces/`).
   - Derives guarded $\mathbb{Z}$-linear transition maps and polynomial step counts directly from raw transition tables.
   - Discharges coverage, mutual exclusivity, and domain closure Verification Conditions (VCs) in **Z3** (`unsat`) and verifies every derived rule against an independent plain-tape simulator.
   - Compiles closed rule systems into exact arbitrary-precision (Big-Int) runners capable of stepping beyond $10^{5200}$ raw transitions.

3. **Batch Orchestration (`batch_verify.py`):**
   - Distributes symbolic verification across all CPU cores, partitioning holdouts into `z3_proven`, `symbolic_open` (Collatz/Antihydra-like), and `irreducible_core`.

---

## Benchmark Summary

| Benchmark / Sweep | Scope & Config | Key Result | Soundness / Validation |
| :--- | :--- | :--- | :--- |
| **TNF Lexicographic** | `250,000` nodes (`20.20s`) | `32,362` HALT · `194,559` Proven · `871` Holdouts | **95.4%** subtree detection |
| **TNF Shuffled** | `250,000` nodes (`--seed 334`, `13.74s`) | `46,423` HALT · `172,148` Proven · `261` Holdouts | **18,195** machines/s (`95.5%` detected) |
| **Plain-Tape Audit** | `50,000` nodes (`--seed 777 --audit 100`) | `332` `NONHALT_PROVEN` audited · `1,065`-step HALT | **0 violations** over `200,000` raw steps |
| **4-State Bouncer** | `1LB1RA_1RC1LB_1LD1RC_1RA1LD` | `2` guarded rules derived in `0.01s` | All Z3 VCs `unsat` · `6/6` exact |
| **Antihydra** | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | `18` rules in `0.18s` · `14,912` Big-Int steps | `20/20` Z3 VCs `unsat` · $\approx 10^{5253.3}$ steps |

---

## Quick Start

### 1. Build
```bash
g++ -O3 -std=c++20 -o rle_engine rle_engine.cpp
g++ -O3 -std=c++20 -o tnf_hunter tnf_hunter.cpp
```

### 2. Run
```bash
# Standalone RLE & Antihydra folding benchmark
./rle_engine

# TNF sweep with plain-tape soundness audit
./tnf_hunter --nodes 250000 --secs 60 --seed 334 --audit 100

# Symbolic derivation & Z3 verification suite
python cegis_verifier.py

# Parallel Z3 classification across all CPU cores
python batch_verify.py --input outputs/bb6_holdouts.txt --prefix seed334
```

---

## Repository Layout

```text
.
├── rle_engine.cpp       # C++20 RLE tape & affine macro-step folding engine
├── tnf_hunter.cpp       # C++20 TNF sweep & plain-tape soundness auditor
├── cegis_verifier.py    # Python Poincaré rule extractor, Z3 prover & Big-Int runner
├── batch_verify.py      # Multi-core parallel batch verifier
├── outputs/             # Auto-generated artifacts (gitignored)
│   ├── bb6_holdouts.txt
│   └── traces/
├── README.md
└── CITATION.cff
```