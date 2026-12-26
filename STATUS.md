# Review status

**Research manuscript. Reviewed by AI systems only. No human expert or journal has reviewed it.**

Proofs, programs and text were produced with heavy use of AI systems.

| Part | State |
|---|---|
| Paper | Three AI readings, each by a system that had not written the paper. The first re-derived the proofs, corrected the convention for losses larger than the installation and one statement in Section 9, added attributions and wrote `independent.py`. The second found no false step, wrote the Lean proof, and added sides two and three and the comparison for six to eight losses. The third found no false step and repeated the finite results of Sections 3, 4, 6 and 7 with new code, on all boards up to side six. |
| `check.py`, `independent.py` | Both run successfully. They cover the finite results and samples of the constructions, not the general theorems. |
| `lean/` | Checked by Lean 4.19.0 with the standard axioms `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`, no other library. The definitions and statements were read against the paper and the source by a separate AI system, which also rebuilt the proof. Ten changed definitions, constants or list entries were rejected. |

## Proved in Lean

The definitions are in `lean/Pmu/Model.lean`, the statements in `lean/Pmu/Main.lean` and `lean/Pmu/Extras.lean`. The letter k is the number of failures, so t = k + 1 in the paper.

| Statement | Lean |
|---|---|
| The observation rules agree with the usual process in rounds | `observed_iff_rounds` |
| At most k losses and exactly k losses are the same test once k devices are installed | `tolerates_iff_exact` |
| Theorem 1, side 6, every k, without and with a cap | `six`, `six_capped`, `six_feasible` |
| Theorem 1, sides 5 and 4 | `five…`, `four…` |
| One optimal installation order for each cap. The statement says that an order exists. The proof uses the lists of Section 3 (`Lists.lean`), layered as in Section 4 | `optimal_order_six`, `…_five`, `…_four` |
| Theorem 2: lower bound for every placement | `general_lower` |
| Theorem 2: feasible exactly for t ≤ (3n−2)b | `general_feasible` |
| Theorem 2: both upper bounds | `general_upper`, `general_upper_capped` |
| The leading term nt/6 for joint growth, uniform in the cap | `leading_term` |
| Sides 2 and 3 without a cap | `two`, `three` |
| The placements with 8 and 10 sites and the failing triple of Section 3 | `eight_sites`, `ten_sites`, `triple_fails` |

The bounds of Theorem 2 are stated without fractions (multiplied by 6 or 2). In place of √n there is an integer s with s² ≤ n, which gives a bound at least as good.

## Not proved in Lean

* The comparison with earlier results, including the entries of the table in the source and the cost nt/4 of repeated ordinary placements.
* The numbers of records in Section 4 and the correctness of the Python programs. The formal proof uses its own finite check.
* The remark that the first five printed sites survive every two losses. `independent.py` checks it.
* Every remark on engineering practice.

## Open

No exact formula is given for sides seven and larger, nor for a cap on sides two and three. The leading term for a fixed number of failures and growing side is not determined.
