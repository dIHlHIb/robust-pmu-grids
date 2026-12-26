/- The three installation lists of the paper (Section 3) and their verification.
Entries: (site, demand reached by the entries before it, 0 if no new demand). Site 8i+j is
row i, column j, both from 1. The three `verify` runs are evaluated by the Lean kernel. -/
import Pmu.Check
namespace Pmu

def full4 : Nat := 129354309120

def list4 : List (Nat × Nat) :=
  [(9, 0), (11, 0), (18, 1), (19, 2), (10, 3), (20, 0), (26, 4), (27, 5), (12, 6), (17, 0), (25,
   7), (28, 0), (33, 8), (35, 0), (34, 9), (36, 0)]

def full5 : Nat := 68437053160960

def list5 : List (Nat × Nat) :=
  [(9, 0), (12, 0), (19, 1), (10, 2), (20, 0), (26, 3), (17, 4), (21, 0), (27, 5), (13, 6), (28,
   0), (37, 7), (18, 8), (33, 0), (35, 9), (36, 10), (34, 0), (44, 11), (41, 0), (45, 12), (42,
   0)]

def full6 : Nat := 35604928818740736

def list6 : List (Nat × Nat) :=
  [(10, 0), (13, 0), (17, 1), (20, 0), (27, 2), (19, 3), (22, 0), (28, 4), (18, 5), (35, 0),
   (26, 6), (34, 0), (41, 7), (36, 8), (42, 0), (46, 9), (9, 10), (49, 0), (37, 11), (21, 0),
   (44, 12), (29, 0), (45, 13), (14, 0), (53, 14), (43, 0), (54, 15), (50, 0)]

theorem board4 : IsBoard 4 full4 := by unfold IsBoard; decide +kernel
theorem verify4 : verify full4 10 list4 0 0 = true := by decide +kernel
theorem good4 : ∀ e ∈ list4, e.2 ≤ 10 ∧ 1 ≤ e.1/8 ∧ e.1/8 ≤ 4 ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ 4 := by decide

theorem board5 : IsBoard 5 full5 := by unfold IsBoard; decide +kernel
theorem verify5 : verify full5 13 list5 0 0 = true := by decide +kernel
theorem good5 : ∀ e ∈ list5, e.2 ≤ 13 ∧ 1 ≤ e.1/8 ∧ e.1/8 ≤ 5 ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ 5 := by decide

theorem board6 : IsBoard 6 full6 := by unfold IsBoard; decide +kernel
theorem verify6 : verify full6 16 list6 0 0 = true := by decide +kernel
theorem good6 : ∀ e ∈ list6, e.2 ≤ 16 ∧ 1 ≤ e.1/8 ∧ e.1/8 ≤ 6 ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ 6 := by decide

end Pmu
