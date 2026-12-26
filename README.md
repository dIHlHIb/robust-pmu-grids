# Robust PMU placement on square grids

**GitHub user dIHlHIb** · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean proof](lean/Pmu/Main.lean) · [Status](STATUS.md)

## Prior work and contribution

[Bjorkman, Conrad and Flagg, §6, p. 17](https://arxiv.org/pdf/2312.07377#page=17) ask for the minimum number of phasor measurement units (PMUs) on the six by six grid and on other squares. For four and five failures, [their Table 1](https://arxiv.org/pdf/2312.07377#page=6) leaves the six-square counts at 8 or 9 and 9 or 10. We obtain **8 and 10**. For six, seven and eight failures the table lists the upper bounds 13, 14 and 15. The minima are 12, 13 and 15. [Morrison's 2020 dissertation, Corollary 3.3.10 and §3.5](https://aimath.org/~hogben/Bjorkman_Dissertation_FINAL.pdf) already gives the unrestricted upper bounds for sides four and five and small exact values. The bound for side four is also [Example 1 of the source, p. 6](https://arxiv.org/pdf/2312.07377#page=6). We prove matching lower bounds for all budgets.

[Pai, Chang and Wang](https://doi.org/10.1016/j.dam.2010.03.001) studied distinct sites. [Smith and Hicks](https://doi.org/10.1002/net.22056) used closed neighborhoods of forts to characterize success. [Digrazia, Lucci and Tolomei, Proposition 3.1 and Corollary 3.2, pp. 5–6](https://arxiv.org/pdf/2612.39908#page=5) give the corresponding failure and feasibility tests at capacity one. Counting copies extends the tests to multisets. The feasibility limit follows from the largest failed set in [Byrne et al., Theorem 3](https://personal.math.vt.edu/gmatthews/failed_power_dom.pdf#page=5). We give exact costs and nested installations on three squares, then use interval bounds to obtain a uniform leading term on growing squares.

## Exact answer and installation orders

Set **t = k + 1** for an integer k ≥ 0. Delete **up to k individual devices** before observation. Each survivor observes its own vertex and every side-adjacent vertex. Any observed vertex with exactly one unobserved neighbor can then observe that neighbor. Repeat to exhaustion. The goal is to observe the whole finite square, with no wraparound.

[Definition 1, p. 3](https://arxiv.org/pdf/2312.07377#page=3) tests **exactly k** failures. We use the nonvacuous reading implicit in [Proposition 2, p. 4](https://arxiv.org/pdf/2312.07377#page=4). With at least k units installed, extend any smaller loss to k and use monotonicity. With fewer than k, an exact-k test alone would have no cases. The source allows unrestricted multiplicities. A finite cap b here is a positive integer.

| Side | Unrestricted minimum | Minimum with capacity b per site | Last feasible t with cap |
|---|---:|---:|---:|
| 4 | ⌈4t/3⌉ | max(⌈4t/3⌉, 2t − 4b) | 10b |
| 5 | ⌈3t/2⌉ | max(⌈3t/2⌉, 2t − 5b) | 13b |
| 6 | ⌈8t/5⌉ | max(⌈8t/5⌉, 2t − 4b) | 16b |

On sides two and three the unrestricted minimum is t.

At fixed capacity, the installation orders in Sections 3–4 attain these counts by adding devices without moving earlier units. For example, on side six with four failures, take eight distinct sites in one-based row and column coordinates.

```text
(1,2)  (1,5)  (2,1)  (2,4)  (3,3)  (2,3)  (2,6)  (3,4)
```

Any four of the eight suffice. At capacity one, next add (2,2) and (4,3). Any five of the ten suffice.

The first five sites in our list survive every two-device loss. Section 3 gives a fort explaining why the specific coordinates printed in [Example 2 of the source](https://arxiv.org/pdf/2312.07377v1#page=6) behave differently. The minimum for two losses is still five.

## Larger squares

For every side n ≥ 2 the minimum is at least t⌈(n+2)/3⌉/2. We construct placements of cost at most

* nt/6 + 24t + 39n + 234 with unrestricted multiplicity
* nt/6 + 40n + 80t√n with any common positive integer cap b, throughout the feasible range t ≤ (3n − 2)b.

Thus **nt/6 is the sharp leading term when n and t both grow**, even with at most one PMU per site. Sections 5–10 prove these bounds. The constructions do not require an optimizer. For sides seven and larger this is not an exact formula.

## Reproduce

In this directory, using Python 3.10 or newer and only its standard library, run

```sh
python3 -B check.py
```

The checker inserts sensors in reachable incomplete observation states. It should report 27, 370 and 5692 distinct failed closed site sets and deletion margins 1 through 10, 13 and 16 respectively. It checks all 39 one-layer demands, the failed patterns and their coverage counts, and tests the layering code.

For a separate audit, run `python3 -B independent.py`. It uses a row recurrence over all forts, checks the same 39 prefixes and two further capacities, and simulates all 70 groups of four and 252 groups of five in the example. It also searches small optima directly. The paper proves the extensions to unbounded budgets and board sizes.

To generate a placement, pass the side and the **number of failures k**. Omit the cap to permit repeated installations.

```sh
python3 -B design.py 6 4 --cap 1
python3 -B design.py 6 15
```

The output is CSV with one-based row, column and unit count. Sum contributions at repeated coordinates. For sides outside 4 through 6 the program uses the general upper-bound constructions. Large output is streamed.

## Lean proof

`lean/` proves the two theorems of the paper from the definitions, for every number of failures, every capacity and every side as stated: the exact minima on sides 4, 5 and 6 with their installation orders, all bounds for larger squares, and the common leading term. Read [Model.lean](lean/Pmu/Model.lean) for the definitions and [Main.lean](lean/Pmu/Main.lean) for the statements. The orders used in the proof are the lists of Section 3. It uses Lean 4.19.0 without further libraries, no `sorry` and no `native_decide`. The last file prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`. To check everything, which takes about one minute with `lean` on the path, run

```sh
sh lean/build.sh
```

The comparison with other work, the record counts of the Python programs and the engineering remarks are not formalized. [STATUS.md](STATUS.md) lists what is and what is not.

## What a failed PMU means here

This is a graph model of losing whole devices. The buses and lines stay in service. A failed unit provides no measurements, and the others work correctly. The guarantee is worst-case and assumes no probabilities.

* **Several PMUs at one bus.** All copies have identical full coverage. Losing one leaves that coverage intact if another survives. Losing three costs three failures, even if a single power, timing or communications outage disables all three. A budget of one does not protect against that shared loss. Capacity one allows one unit per bus.
* **Channels.** The rule assumes enough current channels for every incident branch as well as the local voltage measurement. The device cap places no limit on channels. Splitting the branches among several units changes what a single survivor observes.
* **Zero-injection buses.** The graph lets every observed bus propagate. In a network model, inferring the last branch current by Kirchhoff's current law requires enough information about the net injection, for example a known zero injection. The theorem does not impose a list of eligible buses. With propagation disabled and one unit per bus, a corner has just three possible direct observers. So three losses defeat every such placement.

See [Johnson and Moger, §§2.2.2, 2.2.3, 2.2.7 and 2.2.9](https://doi.org/10.1002/2050-7038.12698) for these modeling distinctions. The counts do not certify numerical state estimation, line contingencies, bad-data detection or a deadline for observation.

## Limits and review

The joint estimate does not determine the leading term at fixed k. The general constructions need not be optimal. The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs and checked the finite results with separate code. No human expert or journal has reviewed this work. The Lean definitions and statements were compared with the paper and with the source by an AI system that did not write them, not by a human expert.

Code is licensed under MIT. Text and the paper are licensed under CC BY 4.0. See [LICENSE](LICENSE).
