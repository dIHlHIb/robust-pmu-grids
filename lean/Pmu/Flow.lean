/- Transfers between rows: any L consecutive rows of a band have weight at least 6L-8, and the
whole board at least 6n (Sections 7 and 8 of the paper). -/
import Pmu.Weights
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

/-- Row i sends d1, d2, u1, u2 units to the rows i+1, i+2, i-1, i-2. -/
structure Flow (n : Nat) (F : Nat → Nat → Prop) (i d1 d2 u1 u2 : Nat) : Prop where
  pay : 1 ≤ i → i ≤ n → 6 ≤ W n F i + d1 + d2 + u1 + u2
  off : i < 3 ∨ n < i + 2 ∨ 6 ≤ W n F i → d1 = 0 ∧ d2 = 0 ∧ u1 = 0 ∧ u2 = 0
  sd : d1 + d2 ≤ 2
  su : u1 + u2 ≤ 2
  hd1 : 1 ≤ d1 → d1 ≤ 1 ∧ 8 ≤ W n F (i+1)
  hd2 : 1 ≤ d2 → 6 ≤ W n F (i+1) ∧ 8 ≤ W n F (i+2)
  hd3 : 2 ≤ d2 → 10 ≤ W n F (i+2)
  hu1 : 1 ≤ u1 → u1 ≤ 1 ∧ 8 ≤ W n F (i-1)
  hu2 : 1 ≤ u2 → 6 ≤ W n F (i-1) ∧ 8 ≤ W n F (i-2)
  hu3 : 2 ≤ u2 → 10 ≤ W n F (i-2)

theorem Lft.flow (h : Fort n F) {i g α β : Nat} (s : Lft n F i g α β) (t : W n F i < 6) :
    ∃ d1 d2 u1 u2, Flow n F i d1 d2 u1 u2 := by
  have h1 := s.lo
  have h2 := s.hi
  have ab := s.mα β s.fβ
  have lb := s.lβ
  have bα := s.away α (h.bSelf s.fα)
  have bβ := s.away β (h.bSelf s.fβ)
  obtain ⟨p, bp, lp⟩ := s.right
  have w4 : 4 ≤ W n F i := by
    have := rc_ge (n := n) (F := F) (i := i) [α-1, α, α+1, p] (by simp; omega)
      (by simpa using ⟨h.bLeft s.fα (by omega), h.bSelf s.fα, h.bRight s.fα (by omega), bp⟩)
    exact Nat.le_trans this (rc_le_W i)
  obtain ⟨L, R, B⟩ := s.down h
  obtain ⟨L', R', B'⟩ := s.flipR.down h.flipR
  rw [W_flipR (by omega) (by omega), W_flipR (by omega) (by omega)] at L' R'
  rw [W_flipR (by omega) (by omega)] at B'
  have e1 : n+1-(n+1-i+1) = i-1 := by omega
  have e2 : n+1-(n+1-i+2) = i-2 := by omega
  simp only [e1, e2] at L' R' B'
  have wl : F (i-1) (α-1) ∨ F (i+1) (α-1) := by
    rcases h.right (i := i) (j := α-1) (by omega) (by omega) (by omega) (by omega)
      (fun f => by have := s.mα _ f; omega) (by rw [Nat.sub_add_cancel (by omega)]; exact s.fα)
      with x | x | x
    · have := s.mα _ x; omega
    · exact Or.inl x
    · exact Or.inr x
  have wr : F (i-1) (β+1) ∨ F (i+1) (β+1) := by
    rcases h.left (i := i) (j := β+1) (by omega) (by omega) (by omega) (by omega)
      (fun f => by have := s.mβ _ f; omega) s.fβ with x | x | x
    · have := s.mβ _ x; omega
    · exact Or.inl x
    · exact Or.inr x
  rcases wl with a | a <;> rcases wr with b | b
  · have := L' a; have := B' a b
    exact ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have := L' a; have := R b
    exact ⟨0, 1, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have := L a; have := R' b
    exact ⟨0, 1, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have := L a; have := B a b
    exact ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- the fort sites of a deficient row lie on one side of g -/
theorem Fort.lft (h : Fort n F) {i g c0 : Nat} (s : Split n F i g) (t : W n F i < 6)
    (f0 : F i c0) (l0 : c0 + 3 ≤ g) : ∃ α β, Lft n F i g α β := by
  obtain ⟨α, fα, mα⟩ := exists_min ⟨c0, f0⟩
  obtain ⟨β, fβ, mβ⟩ := exists_max n ⟨c0, f0⟩ fun x hx => (h.inside hx).2.2.2
  have a := s.away α (h.bSelf fα)
  have b := s.away β (h.bSelf fβ)
  have := mα _ f0
  have d : β < α + 3 := by
    refine Nat.lt_of_not_le fun l => ?_
    have := rc_ge (n := n) (F := F) (i := i) [α-1, α, α+1, β-1, β, β+1] (by simp; omega)
      (by simpa using ⟨h.bLeft fα (by omega), h.bSelf fα, h.bRight fα (by omega),
        h.bLeft fβ (by omega), h.bSelf fβ, h.bRight fβ (by omega)⟩)
    have := rc_le_W (n := n) (F := F) i
    simp at *; omega
  exact ⟨α, β, s, fα, fβ, mα, mβ, by omega⟩

theorem Flow.flipC {i d1 d2 u1 u2 : Nat} (s : Flow n (fun i j => F i (n+1-j)) i d1 d2 u1 u2) :
    Flow n F i d1 d2 u1 u2 := by
  obtain ⟨a, b, c, d, e, f, g, x, y, z⟩ := s
  simp only [W_flipC] at *
  exact ⟨a, b, c, d, e, f, g, x, y, z⟩

theorem Fort.flow (h : Fort n F) (i : Nat) : ∃ d1 d2 u1 u2, Flow n F i d1 d2 u1 u2 := by
  by_cases t : 1 ≤ i ∧ i ≤ n ∧ W n F i < 6
  · obtain ⟨t1, t2, t⟩ := t
    obtain ⟨g, s⟩ := h.split t1 t2 t
    have h1 := s.lo
    have h2 := s.hi
    by_cases e : ∃ c, F i c
    · obtain ⟨c, f⟩ := e
      have aw := s.away c (h.bSelf f)
      rcases aw.2.2 with l | l
      · obtain ⟨α, β, x⟩ := h.lft s t f l
        exact x.flow h t
      · obtain ⟨p, bp, lp⟩ := s.right
        have := s.away p bp
        have s' := s.flipC (by omega)
        have t' : W n (fun i j => F i (n+1-j)) i < 6 := by rw [W_flipC]; exact t
        obtain ⟨α, β, x⟩ := h.flipC.lft (c0 := n+1-c) s' t'
          (by show F i (n+1-(n+1-c)); rw [show n+1-(n+1-c) = c by omega]; exact f) (by omega)
        obtain ⟨d1, d2, u1, u2, y⟩ := x.flow h.flipC t'
        exact ⟨d1, d2, u1, u2, y.flipC⟩
    · have e : ∀ c, ¬F i c := fun c f => e ⟨c, f⟩
      have a := h.empty_down s e
      have b := h.flipR.empty_down s.flipR (fun c => by
        show ¬F (n+1-(n+1-i)) c
        rw [show n+1-(n+1-i) = i by omega]; exact e c)
      rw [W_flipR (by omega) (by omega), W_flipR (by omega) (by omega),
        show n+1-(n+1-i+1) = i-1 by omega, show n+1-(n+1-i+2) = i-2 by omega] at b
      obtain ⟨q, bq, lq⟩ := s.left
      obtain ⟨p, bp, lp⟩ := s.right
      have := rc_ge (n := n) (F := F) (i := i) [q, p] (by simp; omega) (by simpa using ⟨bq, bp⟩)
      have := rc_le_W (n := n) (F := F) i
      simp only [List.length_cons, List.length_nil] at *
      exact ⟨0, 2, 0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases r : 1 ≤ i ∧ i ≤ n
    · exact ⟨0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- what row j receives is covered by its surplus -/
theorem Fort.receive {j : Nat} (j1 : 1 ≤ j) (j2 : j ≤ n)
    {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 : Nat}
    (A : Flow n F (j-2) a1 a2 a3 a4) (B : Flow n F (j-1) b1 b2 b3 b4) (C : Flow n F j c1 c2 c3 c4)
    (D : Flow n F (j+1) d1 d2 d3 d4) (E : Flow n F (j+2) e1 e2 e3 e4) :
    6 + b1 + a2 + d3 + e4 ≤ W n F j + c1 + c2 + c3 + c4 := by
  have x1 := B.hd1
  have x2 := A.hd2
  have x3 := A.hd3
  have x4 := D.hu1
  have x5 := E.hu2
  have x6 := E.hu3
  have x7 := A.off
  have x8 := B.off
  have x9 := D.off
  have p := C.pay j1 j2
  have q := C.off
  have y1 := A.sd
  have y2 := E.su
  rw [Nat.sub_add_cancel j1] at x1
  rw [Nat.add_sub_cancel] at x4 x6
  rw [show j+2-1 = j+1 by omega, Nat.add_sub_cancel] at x5
  by_cases c : 3 ≤ j
  · rw [show j-2+2 = j by omega] at x2 x3
    rw [show j-2+1 = j-1 by omega] at x2
    omega
  · omega

theorem Fort.weight (h : Fort n F) :
    (∀ l L, l + L ≤ n → 6*L ≤ sm L (fun i => W n F (l+i)) + 8) ∧ 6*n ≤ sm n (W n F) := by
  have ⟨d1, hd1⟩ := Classical.axiomOfChoice h.flow
  have ⟨d2, hd2⟩ := Classical.axiomOfChoice hd1
  have ⟨u1, hu1⟩ := Classical.axiomOfChoice hd2
  have ⟨u2, S⟩ := Classical.axiomOfChoice hu1
  have key : ∀ l L, l + L ≤ n →
      6*L + d1 l + d2 l + d2 (l-1) + u1 (l+L+1) + u2 (l+L+1) + u2 (l+L+2) ≤
      sm L (fun i => W n F (l+i)) + d1 (l+L) + d2 (l+L) + d2 (l+L-1) + u1 (l+1) + u2 (l+1) + u2 (l+2) := by
    intro l L
    induction L with
    | zero => intro _; simp only [sm, Nat.add_zero]; omega
    | succ L ih =>
      intro hl
      have ih := ih (by omega)
      have r := Fort.receive (j := l+L+1) (by omega) hl (S _) (S _) (S _) (S _) (S _)
      rw [show l+L+1-2 = l+L-1 by omega, Nat.add_sub_cancel] at r
      simp only [sm]
      rw [show l+(L+1) = l+L+1 by omega, show l+L+1-1 = l+L by omega]
      rw [show l+L+1+1 = l+L+2 by omega] at r ⊢
      omega
  constructor
  · intro l L hl
    have := key l L hl
    have := (S (l+L)).sd
    have := (S (l+L-1)).sd
    have := (S (l+1)).su
    have := (S (l+2)).su
    omega
  · have k := key 0 n (by omega)
    have a := (S n).off (by omega)
    have b := (S (n-1)).off (by omega)
    have c := (S 1).off (by omega)
    have d := (S 2).off (by omega)
    simp only [Nat.zero_add] at k
    have e : sm n (fun i => W n F i) = sm n (W n F) := rfl
    omega

/-- without marked hits the weights are plain counts -/
theorem Fort.plain (h : Fort n F) {l L : Nat} (hL : l + L ≤ n)
    (u : ∀ i j, l < i → i ≤ l + L → Band n F i j → ¬Marked n i j) :
    6*L ≤ sm L (fun i => rc n F (l+i)) + 8 := by
  have := h.weight.1 l L hL
  have e : sm L (fun i => W n F (l+i)) = sm L (fun i => rc n F (l+i)) :=
    sm_congr fun i a b => sm_congr fun j _ _ => by
      by_cases c : Band n F (l+i) j
      · rw [on_pos c, on_pos c]; unfold wt; rw [on_neg (u _ _ (by omega) (by omega) c)]
      · rw [on_neg c, on_neg c]
  omega

end Pmu
