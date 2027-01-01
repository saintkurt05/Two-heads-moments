<div align="center">

# Two Heads in a Row

**Toss a coin until you get two heads in a row. Every moment and every cumulant of the wait is an even number, and here is a machine-checked proof.**

[![verify](https://github.com/saintkurt05/two-heads-moments/actions/workflows/verify.yml/badge.svg)](https://github.com/saintkurt05/two-heads-moments/actions/workflows/verify.yml)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-2b6cb0)
![Mathlib 4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-2b6cb0)
![sorry: 0](https://img.shields.io/badge/sorry-0-2f855a)
![axioms: standard](https://img.shields.io/badge/axioms-standard%20only-2f855a)
![License: MIT](https://img.shields.io/badge/license-MIT-4a5568)

[The result](#the-result) · [Verify it](#verify-it) · [How the proof works](#how-the-proof-works) · [What was known](#what-was-known) · [AI disclosure](#ai-disclosure)

</div>

## The result

Let `T` be the number of fair-coin tosses until two heads in a row first appear. Then `P(T = k) = F(k-1) / 2^k`, where `F` is the Fibonacci sequence, and the average wait is 6 tosses.

For every `n ≥ 1`:

| Quantity | First values (n = 1, 2, 3, …) | Claim | OEIS |
| --- | --- | --- | --- |
| Raw moment `E[T^n]` | 6, 58, 822, 15514, 366006 | even integer | [A302922](https://oeis.org/A302922) |
| Central moment `E[(T-6)^n]` | 0, 22, 210, 4426, 102330 | even integer | [A302924](https://oeis.org/A302924) |
| Cumulant | 6, 22, 210, 2974, 56130 | even integer | [A302926](https://oeis.org/A302926) |

To see exactly what is claimed without reading the proof, open [`Challenge.lean`](Challenge.lean). It is one short file of definitions and statements.

The OEIS entries word these as patterns that "appear" to hold. Part of this was already known: see [What was known](#what-was-known). The Lean statement uses Mathlib's own `moment`, `centralMoment` and `cgf`:

```lean
theorem two_heads_even (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℕ, Even m ∧ moment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ centralMoment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ iteratedDeriv n (cgf T tossMeasure) 0 = m)
```

`tossMeasure` is the distribution on `ℕ` given by `F(k-1) / 2^k`. A separate theorem, `prob_eq_count`, ties it to coins: exactly `F(k-1)` of the `2^k` toss strings of length `k` first show two heads in a row at the end. The project does not build an infinite sequence of tosses.

## Verify it

You need [elan](https://github.com/leanprover/elan), the Lean version manager. From the project folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads a prebuilt Mathlib (several GB). The build should finish without errors and print:

```text
'TwoHeads.two_heads_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoHeads.prob_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those are Lean's three standard axioms. An unfinished proof would show `sorryAx` in that list. Three warnings about `sorry` appear only if you build `Challenge`, where the proofs are left out on purpose.

Two stricter checks run on GitHub for every change. They need Linux, because they use the `bwrap` sandbox:

| Command | What it confirms |
| --- | --- |
| `lake comparator --paranoid` | The proved theorems match `Challenge.lean` exactly, use only the three standard axioms, and pass Lean's kernel and the other proof checkers bundled with Lean |
| `lake check` | The whole project passes when its exported proof is replayed through Lean's kernel |

## How the proof works

```mermaid
flowchart TD
    A["Count toss strings<br/>P(T=k) = F(k-1)/2^k"]:::blue --> B["First-step identity<br/>for E[f(T)]"]:::blue
    B --> C["Recurrence for<br/>raw moments"]:::gold
    C --> D["Raw moments even"]:::green
    D --> E["Central moments even<br/>(binomial expansion)"]:::green
    D --> F["Cumulants even<br/>(differentiate M' = K'M)"]:::green
    classDef blue fill:#bee3f8,stroke:#2b6cb0,color:#1a365d
    classDef gold fill:#fefcbf,stroke:#b7791f,color:#5f370e
    classDef green fill:#c6f6d5,stroke:#2f855a,color:#1c4532
```

1. **First step.** The Fibonacci rule gives `4·E[f(T)] = f(2) + 2·E[f(T+1)] + E[f(T+2)]` whenever the sums converge.
2. **Recurrence (the key lemma).** Taking `f(x) = x^n` and expanding, the raw moments `a(n)` satisfy
   `a(n) = 2^n + Σ_{i<n} C(n,i)·(2 + 2^(n-i))·a(i)`.
   For `n ≥ 1` every term on the right is even, so `a(n)` is an even integer.
3. **Central moments.** `E[(T-6)^n] = Σ C(n,i)·a(i)·(-6)^(n-i)`. The `i = 0` term is a power of 6, and every other term contains an even `a(i)`.
4. **Cumulants.** With `M` the moment generating function and `K = log M`, differentiating `M' = K'·M` gives
   `κ(n+1) = a(n+1) - Σ_{i<n} C(n,i)·κ(i+1)·a(n-i)`, and induction finishes it.

The hardest part in Lean is the analysis, not the parity: proving the series converge, and that `M` is finite near 0 so its derivatives really are the moments.

| File | Contents |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The statement alone, with its proofs left as `sorry` on purpose |
| [`TwoHeads/Basic.lean`](TwoHeads/Basic.lean) | Distribution, convergence, first-step identity, recurrence |
| [`TwoHeads/Coins.lean`](TwoHeads/Coins.lean) | Counts toss strings to show the distribution is the right one |
| [`TwoHeads/Main.lean`](TwoHeads/Main.lean) | Probability measure and the three theorems |
| [`TwoHeads.lean`](TwoHeads.lean) | Sanity checks against OEIS values, axiom report |
| [`comparator.json`](comparator.json) | Which theorems `lake comparator` compares |
| [`formalization.yaml`](formalization.yaml) | Sources, related work, AI use and review status, in a standard format |

## What was known

- **Raw moments: mostly known.** Jia Huang, [*Moments for generalizations of a coin flip game*](https://arxiv.org/abs/2605.19904) (2026), proves they are integers. Theorem 3.1 there, with `p = 1/2` and `k = 2`, is the recurrence used here, and evenness follows from it in one line. A [Lean formalization of that paper](https://github.com/google-deepmind/formal-papers-2026) already exists. The same first-step recurrence, for `T - 1`, goes back to Benjamin, Neer, Otero and Sellers, [*A Probabilistic View of Certain Weighted Fibonacci Sums*](https://math.hmc.edu/wp-content/uploads/sites/5/2019/06/A-Probabilistic-View-of-Certain-Weighted-Fibonacci-Sums.pdf), Fibonacci Quarterly 41 (2003), 360-364. Neither paper states the evenness.
- **Central moments: a short step from there**, using the binomial formula. I found no earlier written proof.
- **Cumulants:** I found no earlier proof. The argument is a short induction on the standard moment-cumulant recurrence.
- I searched OEIS, GitHub and the web (including arXiv) on 1 January 2027. A search can miss things, so please open an issue if you know of earlier work.
- **OEIS status:** a [proposed edit to A302926](https://oeis.org/draft/A302926) pointing here was submitted on 1 January 2027 and is waiting for editor review.
- The argument is short and elementary. This is a formal proof of small remarks that the OEIS still words as "appears to be", not the solution of a famous problem.

## AI disclosure

The conjecture search, the proof, the Lean code and this README were produced with Claude (Anthropic) running in Claude Code, directed by Kurt Encarnacion. Lean checks that the proofs follow from the definitions. Whether the definitions match the OEIS wording is a human judgement, so the statement is worth reading for yourself. There has been no independent human review.

## Credits

The sequences and the original observations are by Albert Gordon Smith (2018), in the [OEIS](https://oeis.org/) entries above. The separate statement file, the two checks and the metadata follow the layout of Sean Michael S. Caguiwa's [erdos1045-even](https://github.com/SeanYooo/erdos1045-even). Built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## License

[MIT](LICENSE)
