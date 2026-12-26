/-
The model. Everything a reader needs in order to understand the final statements
(`Main.lean`) is defined in this file.

A placement of measurement units (PMUs) on the n by n grid is a multiset of sites. Devices
fail one by one. The survivors observe the grid by the two power domination rules.
-/
namespace Pmu

/-- A site of the n by n grid: (row, column), both counted from 0. -/
abbrev Site (n : Nat) := Fin n × Fin n

/-- Two sites are adjacent if they share a side: same row and neighbouring columns, or same
column and neighbouring rows. No wrap-around, no diagonals. -/
def Adj {n : Nat} (x y : Site n) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

/-- The sites observed when working devices stand exactly on the sites in `S`:
* a device observes its own site,
* a device observes every adjacent site,
* an observed site `x`, all of whose neighbours except possibly `y` are observed,
  observes its neighbour `y`.
These rules are repeated until nothing changes (least set closed under the rules).
`Rounds.lean` proves that this is the same as running the rule "an observed site with exactly
one unobserved neighbour observes it" round by round. -/
inductive Observed {n : Nat} (S : Site n → Prop) : Site n → Prop
  | own {x} : S x → Observed S x
  | next {x y} : S x → Adj x y → Observed S y
  | force {x y} : Observed S x → Adj x y → (∀ z, Adj x z → z ≠ y → Observed S z) →
      Observed S y

/-- A placement: how many devices stand on each site (a multiset of sites). The same type
describes which devices fail: how many on each site. -/
abbrev Load (n : Nat) := Site n → Nat

/-- The number of devices. -/
def total {n : Nat} (w : Load n) : Nat :=
  ((List.finRange n).map fun i => ((List.finRange n).map fun j => w (i, j)).sum).sum

/-- `w` tolerates `k` failures: whichever at most `k` devices fail (`f x` of the `w x` devices
on site `x`), the sites that keep at least one device observe the whole grid.
`Rounds.lean` proves that "at most `k`" can be replaced by "exactly `k`" if at least `k`
devices are installed. -/
def Tolerates {n : Nat} (k : Nat) (w : Load n) : Prop :=
  ∀ f : Load n, (∀ x, f x ≤ w x) → total f ≤ k → ∀ x, Observed (fun y => 0 < w y - f y) x

/-- The capacity: `none` is no restriction, `some b` allows at most `b` devices per site. -/
def Within {n : Nat} : Option Nat → Load n → Prop
  | none, _ => True
  | some b, w => ∀ x, w x ≤ b

/-- `m` is the minimum number of devices that tolerate `k` failures on the n by n grid. -/
def IsMinimum (n k : Nat) (cap : Option Nat) (m : Nat) : Prop :=
  (∃ w : Load n, Within cap w ∧ Tolerates k w ∧ total w = m) ∧
  ∀ w : Load n, Within cap w → Tolerates k w → m ≤ total w

/-- The placement after the first `m` steps of an installation order `s`. -/
def installed {n : Nat} (s : Nat → Site n) (m : Nat) : Load n :=
  fun x => ((List.range m).map s).count x

end Pmu
