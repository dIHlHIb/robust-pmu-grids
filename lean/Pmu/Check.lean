/- A small verified checker: every fort band meets every prefix of a list of sites often enough.

A set of sites on a board of side at most 6 is a number: site (i, j), 1 ≤ i, j ≤ 6, is bit 8i+j.
The checker walks through the list and splits: either the fort band contains the next site
(one more hit) or it does not (then the star of that site, and whatever it forces, misses the
fort). -/
import Pmu.Fort
namespace Pmu
open Classical

/-- `f x`, but the kernel computes `x` first. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- bits with exactly one of their four neighbours in D -/
def ones (D : Nat) : Nat :=
  force (D <<< 1) fun a => force (D >>> 1) fun b => force (D <<< 8) fun c =>
  force (D >>> 8) fun d => force (a ^^^ b ^^^ c ^^^ d) fun x =>
  x ^^^ (x &&& ((a &&& b) ||| (c &&& d)))

/-- one simultaneous round of forcing -/
def step (full U : Nat) : Nat :=
  force (ones (full ^^^ U) &&& (full &&& U)) fun s =>
  U ||| (full &&& ((s <<< 1) ||| (s >>> 1) ||| (s <<< 8) ||| (s >>> 8)))

def close (full : Nat) : Nat → Nat → Nat
  | 0, U => U
  | f+1, U => force (step full U) fun V => bif Nat.beq V U then U else close full f V

def star (full v : Nat) : Nat :=
  full &&& ((1 <<< v) ||| (1 <<< (v-1)) ||| (1 <<< (v+1)) ||| (1 <<< (v-8)) ||| (1 <<< (v+8)))

/-- entries: (site, number of hits needed before this site is used); D: needed at the end -/
def verify (full D : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], U, z => Nat.beq U full || Nat.ble D z
  | (v, nd) :: r, U, z =>
    Nat.beq U full || (Nat.ble nd z && (Nat.ble D z ||
      force (star full v) fun s =>
        bif Nat.beq (s &&& U) s then verify full D r U z
        else force (z+1) (fun z' => verify full D r U z') &&
          force (close full 36 (U ||| s)) fun V => verify full D r V z))

/-- demand certified after m entries -/
def miles (D : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => D
  | (_, nd) :: _, 0 => nd
  | _ :: r, m+1 => miles D r m

/-- hits among the first m entries -/
noncomputable def hits (B : Nat → Nat → Prop) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | (v, _) :: r, m+1 => on (B (v/8) (v%8)) 1 + hits B r m

/-- `full` is the board of side n -/
def IsBoard (n full : Nat) : Prop :=
  n ≤ 6 ∧ ∀ i, i < 8 → ∀ j, j < 8 →
    full.testBit (8*i+j) = decide (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n)

def Dis (F : Nat → Nat → Prop) (U : Nat) : Prop := ∀ i j, F i j → U.testBit (8*i+j) = false

theorem ones_bit (D u : Nat) (hu : 8 ≤ u) (h : (ones D).testBit u = true) :
    (D.testBit (u-1) = true → D.testBit (u+1) = false ∧ D.testBit (u-8) = false ∧ D.testBit (u+8) = false) ∧
    (D.testBit (u+1) = true → D.testBit (u-1) = false ∧ D.testBit (u-8) = false ∧ D.testBit (u+8) = false) ∧
    (D.testBit (u-8) = true → D.testBit (u-1) = false ∧ D.testBit (u+1) = false ∧ D.testBit (u+8) = false) ∧
    (D.testBit (u+8) = true → D.testBit (u-1) = false ∧ D.testBit (u+1) = false ∧ D.testBit (u-8) = false) := by
  simp only [ones, force_eq, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm 1 u, Nat.add_comm 8 u,
    decide_eq_true (show u ≥ 1 by omega), decide_eq_true (show u ≥ 8 by omega), Bool.true_and] at h
  revert h
  cases D.testBit (u-1) <;> cases D.testBit (u+1) <;> cases D.testBit (u-8) <;>
    cases D.testBit (u+8) <;> simp

variable {n full : Nat} {F : Nat → Nat → Prop}

theorem step_dis (hb : IsBoard n full) (hF : Fort n F) {U : Nat} (h : Dis F U) :
    Dis F (step full U) := by
  intro i j f
  have b := hF.inside f
  have hn := hb.1
  have hD : ∀ i j, F i j → (full ^^^ U).testBit (8*i+j) = true := by
    intro i j f
    have b := hF.inside f
    rw [Nat.testBit_xor, h i j f, hb.2 i (by omega) j (by omega), decide_eq_true b]; rfl
  -- a bit s that forces its only dark neighbour is on the board and outside F
  have hs : ∀ i j, i < 8 → j < 8 →
      (ones (full ^^^ U) &&& (full &&& U)).testBit (8*i+j) = true →
      (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) ∧ ¬F i j ∧ (ones (full ^^^ U)).testBit (8*i+j) = true := by
    intro i j hi hj t
    rw [Nat.testBit_and, Nat.testBit_and, hb.2 i hi j hj] at t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    refine ⟨t.2.1, fun f => ?_, t.1⟩
    rw [h i j f] at t; exact absurd t.2.2 (by simp)
  refine Bool.eq_false_iff.mpr fun c => ?_
  simp only [step, force_eq, Nat.testBit_or, h i j f, Bool.false_or, Nat.testBit_and full,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at c
  rcases c.2 with ((c | c) | c) | c
  · -- forced from (i, j-1)
    have e : 8*i+j-1 = 8*i+(j-1) := by omega
    rw [e] at c
    obtain ⟨bb, nf, o⟩ := hs i (j-1) (by omega) (by omega) c.2
    have o := (ones_bit _ _ (by omega) o).2.1
    have e1 : 8*i+(j-1)+1 = 8*i+j := by omega
    have e2 : 8*i+(j-1)-1 = 8*i+(j-1-1) := by omega
    have e3 : 8*i+(j-1)-8 = 8*(i-1)+(j-1) := by omega
    have e4 : 8*i+(j-1)+8 = 8*(i+1)+(j-1) := by omega
    rw [e1, e2, e3, e4] at o
    have o := o (hD i j f)
    have f' : F i (j-1+1) := by rw [Nat.sub_add_cancel b.2.2.1]; exact f
    rcases hF.right bb.1 bb.2.1 bb.2.2.1 bb.2.2.2 nf f' with g | g | g <;> have g := hD _ _ g
    · rw [o.1] at g; cases g
    · rw [o.2.1] at g; cases g
    · rw [o.2.2] at g; cases g
  · -- from (i, j+1)
    have e : 1+(8*i+j) = 8*i+(j+1) := by omega
    rw [e] at c
    obtain ⟨bb, nf, o⟩ := hs i (j+1) (by omega) (by omega) c
    have o := (ones_bit _ _ (by omega) o).1
    have e1 : 8*i+(j+1)-1 = 8*i+j := by omega
    have e2 : 8*i+(j+1)+1 = 8*i+(j+1+1) := by omega
    have e3 : 8*i+(j+1)-8 = 8*(i-1)+(j+1) := by omega
    have e4 : 8*i+(j+1)+8 = 8*(i+1)+(j+1) := by omega
    rw [e1, e2, e3, e4] at o
    have o := o (hD i j f)
    rcases hF.left bb.1 bb.2.1 bb.2.2.1 bb.2.2.2 nf f with g | g | g <;> have g := hD _ _ g
    · rw [o.1] at g; cases g
    · rw [o.2.1] at g; cases g
    · rw [o.2.2] at g; cases g
  · -- from (i-1, j)
    have e : 8*i+j-8 = 8*(i-1)+j := by omega
    rw [e] at c
    obtain ⟨bb, nf, o⟩ := hs (i-1) j (by omega) (by omega) c.2
    have o := (ones_bit _ _ (by omega) o).2.2.2
    have e1 : 8*(i-1)+j+8 = 8*i+j := by omega
    have e2 : 8*(i-1)+j-1 = 8*(i-1)+(j-1) := by omega
    have e3 : 8*(i-1)+j+1 = 8*(i-1)+(j+1) := by omega
    have e4 : 8*(i-1)+j-8 = 8*(i-1-1)+j := by omega
    rw [e1, e2, e3, e4] at o
    have o := o (hD i j f)
    have f' : F (i-1+1) j := by rw [Nat.sub_add_cancel b.1]; exact f
    rcases hF.down bb.1 bb.2.1 bb.2.2.1 bb.2.2.2 nf f' with g | g | g <;> have g := hD _ _ g
    · rw [o.2.2] at g; cases g
    · rw [o.1] at g; cases g
    · rw [o.2.1] at g; cases g
  · -- from (i+1, j)
    have e : 8+(8*i+j) = 8*(i+1)+j := by omega
    rw [e] at c
    obtain ⟨bb, nf, o⟩ := hs (i+1) j (by omega) (by omega) c
    have o := (ones_bit _ _ (by omega) o).2.2.1
    have e1 : 8*(i+1)+j-8 = 8*i+j := by omega
    have e2 : 8*(i+1)+j-1 = 8*(i+1)+(j-1) := by omega
    have e3 : 8*(i+1)+j+1 = 8*(i+1)+(j+1) := by omega
    have e4 : 8*(i+1)+j+8 = 8*(i+1+1)+j := by omega
    rw [e1, e2, e3, e4] at o
    have o := o (hD i j f)
    rcases hF.up bb.1 bb.2.1 bb.2.2.1 bb.2.2.2 nf f with g | g | g <;> have g := hD _ _ g
    · rw [o.2.2] at g; cases g
    · rw [o.1] at g; cases g
    · rw [o.2.1] at g; cases g

theorem close_dis (hb : IsBoard n full) (hF : Fort n F) (f : Nat) {U : Nat} (h : Dis F U) :
    Dis F (close full f U) := by
  induction f generalizing U with
  | zero => exact h
  | succ f ih =>
    simp only [close, force_eq]
    cases Nat.beq (step full U) U
    · exact ih (step_dis hb hF h)
    · exact h

theorem star_dis (hb : IsBoard n full) (hF : Fort n F) {v : Nat}
    (hv : 1 ≤ v/8 ∧ v/8 ≤ n ∧ 1 ≤ v%8 ∧ v%8 ≤ n) (h : ¬Band n F (v/8) (v%8)) :
    Dis F (star full v) := by
  intro i j f
  have b := hF.inside f
  have hn := hb.1
  refine Bool.eq_false_iff.mpr fun c => h ⟨hv, ?_⟩
  simp only [star, Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  have tr : ∀ a b, i = a → j = b → F a b := fun a b e g => e ▸ g ▸ f
  rcases c.2 with (((c | c) | c) | c) | c
  · exact Or.inl (tr _ _ (by omega) (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (tr _ _ (by omega) (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (tr _ _ (by omega) (by omega)))))
  · exact Or.inr (Or.inl (tr _ _ (by omega) (by omega)))
  · exact Or.inr (Or.inr (Or.inl (tr _ _ (by omega) (by omega))))

theorem not_full (hb : IsBoard n full) (hF : Fort n F) (h : Dis F full) : False := by
  obtain ⟨i, j, f⟩ := hF.some
  have b := hF.inside f
  have hn := hb.1
  have := h i j f
  rw [hb.2 i (by omega) j (by omega), decide_eq_true b] at this
  cases this

theorem miles_le {D : Nat} : ∀ (r : List (Nat × Nat)), (∀ e ∈ r, e.2 ≤ D) → ∀ m, miles D r m ≤ D
  | [], _, _ => Nat.le_refl _
  | (_, _) :: _, h, 0 => h _ List.mem_cons_self
  | _ :: r, h, m+1 => miles_le r (fun e he => h e (List.mem_cons_of_mem _ he)) m

theorem verify_sound (hb : IsBoard n full) (hF : Fort n F) {D : Nat} (r : List (Nat × Nat))
    (hr : ∀ e ∈ r, e.2 ≤ D ∧ 1 ≤ e.1/8 ∧ e.1/8 ≤ n ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ n) (U z : Nat)
    (hU : Dis F U) (h : verify full D r U z = true) (m : Nat) :
    miles D r m ≤ z + hits (Band n F) r m := by
  induction r generalizing U z m with
  | nil =>
    simp only [verify, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with h | h
    · subst h; exact (not_full hb hF hU).elim
    · exact Nat.le_trans h (Nat.le_add_right _ _)
  | cons e r ih =>
    obtain ⟨v, nd⟩ := e
    have hr' : ∀ e ∈ r, e.2 ≤ D ∧ 1 ≤ e.1/8 ∧ e.1/8 ≤ n ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ n :=
      fun e he => hr e (List.mem_cons_of_mem _ he)
    have hv := hr _ List.mem_cons_self
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, force_eq] at h
    rcases h with h | ⟨h1, h | h⟩
    · subst h; exact (not_full hb hF hU).elim
    · exact Nat.le_trans (miles_le _ (fun e he => (hr e he).1) m)
        (Nat.le_trans h (Nat.le_add_right _ _))
    · cases m with
      | zero => exact Nat.le_trans h1 (Nat.le_add_right _ _)
      | succ m =>
        show miles D r m ≤ z + (on (Band n F (v/8) (v%8)) 1 + hits (Band n F) r m)
        cases hc : Nat.beq (star full v &&& U) (star full v) with
        | true =>
          rw [hc] at h
          have := ih hr' U z hU h m
          omega
        | false =>
          rw [hc] at h
          simp only [cond_false, Bool.and_eq_true] at h
          by_cases hB : Band n F (v/8) (v%8)
          · rw [on_pos hB]
            have := ih hr' U (z+1) hU h.1 m
            omega
          · have h3 : Dis F (U ||| star full v) := fun i j f => by
              rw [Nat.testBit_or, hU i j f, star_dis hb hF hv.2 hB i j f]; rfl
            have := ih hr' _ z (close_dis hb hF 36 h3) h.2 m
            omega

end Pmu
