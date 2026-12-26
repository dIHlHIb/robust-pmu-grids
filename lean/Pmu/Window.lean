/- The local estimate of Section 9: a band that meets column x inside a slab of L rows has at
least 3L-6 sites within 5L columns of x. -/
import Pmu.Flow
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

theorem Fort.nearDown (h : Fort n F) {j : Nat} (hj : j + 1 ≤ n) (m : Nat) : ∀ r c, F r c →
    r + m = j → ∃ c', (F j c' ∨ F (j+1) c') ∧ c' ≤ c + m ∧ c ≤ c' + m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro r c f e
    by_cases m0 : m = 0
    · subst m0
      have e : r = j := e
      subst e; exact ⟨c, Or.inl f, by omega, by omega⟩
    · rcases h.incDown f (by omega) with x | x | x | x
      · obtain ⟨c', a, b, d⟩ := ih (m-1) (by omega) _ _ x (by omega)
        exact ⟨c', a, by omega, by omega⟩
      · obtain ⟨c', a, b, d⟩ := ih (m-1) (by omega) _ _ x (by omega)
        exact ⟨c', a, by omega, by omega⟩
      · obtain ⟨c', a, b, d⟩ := ih (m-1) (by omega) _ _ x (by omega)
        exact ⟨c', a, by omega, by omega⟩
      · by_cases m1 : m = 1
        · have : r + 2 = j + 1 := by omega
          rw [this] at x
          exact ⟨c, Or.inr x, by omega, by omega⟩
        · obtain ⟨c', a, b, d⟩ := ih (m-2) (by omega) _ _ x (by omega)
          exact ⟨c', a, by omega, by omega⟩

theorem Fort.nearUp (h : Fort n F) {j : Nat} (hj : 1 ≤ j) (m r c : Nat) (f : F r c)
    (e : j + 1 + m = r) : ∃ c', (F j c' ∨ F (j+1) c') ∧ c' ≤ c + m ∧ c ≤ c' + m := by
  have b := h.inside f
  obtain ⟨c', a, b, d⟩ := h.flipR.nearDown (j := n-j) (by omega) m (n+1-r) c
    (by show F (n+1-(n+1-r)) c; rw [show n+1-(n+1-r) = r by omega]; exact f) (by omega)
  rw [show n+1-(n-j) = j+1 by omega, show n+1-(n-j+1) = j by omega] at a
  exact ⟨c', a.symm, b, d⟩

/-- every pair of consecutive slab rows has a fort site near any band site of the slab -/
theorem Fort.pairNear (h : Fort n F) {a L x y j : Nat} (hL : a + L ≤ n) (b : Band n F y x)
    (y1 : a < y) (y2 : y ≤ a + L) (j1 : a < j) (j2 : j + 1 ≤ a + L) :
    ∃ c, (F j c ∨ F (j+1) c) ∧ c ≤ x + L + 1 ∧ x ≤ c + L + 1 := by
  have ⟨r, c, f, r1, r2, c1, c2⟩ : ∃ r c, F r c ∧ y ≤ r + 1 ∧ r ≤ y + 1 ∧ c ≤ x + 1 ∧ x ≤ c + 1 := by
    rcases b.2 with f | f | f | f | f
    · exact ⟨_, _, f, by omega, by omega, by omega, by omega⟩
    · exact ⟨_, _, f, by omega, by omega, by omega, by omega⟩
    · exact ⟨_, _, f, by omega, by omega, by omega, by omega⟩
    · exact ⟨_, _, f, by omega, by omega, by omega, by omega⟩
    · exact ⟨_, _, f, by omega, by omega, by omega, by omega⟩
  by_cases l : r ≤ j
  · obtain ⟨c', p, q, s⟩ := h.nearDown (j := j) (by omega) (j-r) r c f (by omega)
    exact ⟨c', p, by omega, by omega⟩
  · obtain ⟨c', p, q, s⟩ := h.nearUp (j := j) (by omega) (r-(j+1)) r c f (by omega)
    exact ⟨c', p, by omega, by omega⟩

/-- the propagation ray -/
theorem Fort.ray (h : Fort n F) (s : Nat) : ∀ j p, F j p → p + s ≤ n → s ≤ j →
    (∀ c, p < c → c ≤ p + 2*s → ¬F j c ∧ ¬F (j+1) c) → F (j-s) (p+s) := by
  induction s with
  | zero => intro j p f _ _ _; exact f
  | succ s ih =>
    intro j p f l sj g
    have b := h.inside f
    have x : F (j-1) (p+1) := by
      rcases h.left (j := p+1) b.1 b.2.1 (by omega) (by omega) (g _ (by omega) (by omega)).1 f
        with x | x | x
      · exact ((g _ (by omega) (by omega)).1 x).elim
      · exact x
      · exact ((g _ (by omega) (by omega)).2 x).elim
    have y := ih (j-1) (p+1) x (by omega) (by omega) fun c c1 c2 => by
      rw [Nat.sub_add_cancel b.1]
      refine ⟨fun k => ?_, (g c (by omega) (by omega)).1⟩
      have z := h.incDown k (by omega)
      rw [Nat.sub_add_cancel b.1, show j-1+2 = j+1 by omega] at z
      rcases z with z | z | z | z
      · exact (g _ (by omega) (by omega)).1 z
      · exact (g _ (by omega) (by omega)).1 z
      · exact (g _ (by omega) (by omega)).1 z
      · exact (g _ (by omega) (by omega)).2 z
    rw [show j-1-s = j-(s+1) by omega, show p+1+s = p+(s+1) by omega] at y
    exact y

theorem Fort.rayDown (h : Fort n F) (s j p : Nat) (f : F (j+1) p) (l : p + s ≤ n)
    (sj : j + 1 + s ≤ n) (g : ∀ c, p < c → c ≤ p + 2*s → ¬F j c ∧ ¬F (j+1) c) :
    F (j+1+s) (p+s) := by
  have b := h.inside f
  have := h.flipR.ray s (n-j) p
    (by show F (n+1-(n-j)) p; rw [show n+1-(n-j) = j+1 by omega]; exact f) l (by omega)
    fun c c1 c2 => by
      rw [show n+1-(n-j) = j+1 by omega, show n+1-(n-j+1) = j by omega]
      exact (g c c1 c2).symm
  rw [show n+1-(n-j-s) = j+1+s by omega] at this
  exact this

/-- band sites of row i within R columns of x -/
noncomputable def cw (n : Nat) (F : Nat → Nat → Prop) (x R i : Nat) : Nat :=
  sm n fun j => on ((x ≤ j + R ∧ j ≤ x + R) ∧ Band n F i j) 1

theorem on_list {n : Nat} {P : Nat → Prop} (l : List Nat) (nd : l.Nodup)
    (h : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n ∧ P x) : l.length ≤ sm n fun j => on (P j) 1 := by
  refine Nat.le_trans ?_ (sm_list (fun j => on (P j) 1) l nd fun x hx =>
    ⟨(h x hx).1, (h x hx).2.1⟩)
  clear nd
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [on_pos (h a List.mem_cons_self).2.2]; omega

theorem cw_ge {x R i : Nat} (l : List Nat) (nd : l.Nodup)
    (h : ∀ c ∈ l, (x ≤ c + R ∧ c ≤ x + R) ∧ Band n F i c) : l.length ≤ cw n F x R i :=
  on_list l nd fun c hc => ⟨(h c hc).2.1.2.2.1, (h c hc).2.1.2.2.2, h c hc⟩

theorem cw_flipC {x R i : Nat} (x2 : x ≤ n) :
    cw n (fun i j => F i (n+1-j)) (n+1-x) R i = cw n F x R i := by
  unfold cw
  rw [← sm_reflect n fun j => on ((x ≤ j + R ∧ j ≤ x + R) ∧ Band n F i j) 1]
  refine sm_congr fun j a b => on_congr ?_ 1
  rw [band_flipC a b]
  exact and_congr_left fun _ => by omega

/-- four sparse rows are impossible (x in the left half) -/
theorem Fort.four_half (h : Fort n F) {a L x y : Nat} (h40 : 40 ≤ L) (h12 : 12*L ≤ n)
    (hL : a + L ≤ n) (b : Band n F y x) (y1 : a < y) (y2 : y ≤ a + L) (hx : 2*x ≤ n + 1)
    {j1 j2 j3 j4 : Nat} (l0 : a < j1) (l1 : j1 < j2) (l2 : j2 < j3) (l3 : j3 < j4)
    (l4 : j4 ≤ a + L) (s1 : cw n F x (5*L) j1 ≤ 2) (s2 : cw n F x (5*L) j2 ≤ 2)
    (s4 : cw n F x (5*L) j4 ≤ 2) : False := by
  obtain ⟨c0, f0, c1, c2⟩ := h.pairNear hL b y1 y2 (j := j2) (by omega) (by omega)
  have bd : ∀ c, F j2 c ∨ F (j2+1) c → Band n F j2 c := fun c f => by
    rcases f with f | f
    · exact h.bSelf f
    · exact h.bUp f (by omega)
  -- the group
  have ⟨p, fp, p1, p2, gap⟩ : ∃ p, (F j2 p ∨ F (j2+1) p) ∧ x ≤ p + L + 1 ∧ p ≤ x + 3*L + 1 ∧
      ∀ c, p < c → c ≤ p + (2*L-2) → ¬F j2 c ∧ ¬F (j2+1) c := by
    by_cases e : ∃ c, (F j2 c ∨ F (j2+1) c) ∧ c ≠ c0 ∧ c ≤ c0 + 2*L ∧ c0 ≤ c + 2*L
    · obtain ⟨c, f, ne, e1, e2⟩ := e
      have third : ∀ d, max c0 c < d → d ≤ max c0 c + (2*L-2) → ¬(F j2 d ∨ F (j2+1) d) := by
        intro d d1 d2 f'
        have := cw_ge (n := n) (F := F) (x := x) (R := 5*L) (i := j2) [c0, c, d]
          (by simp; omega) (by
            simpa using ⟨⟨by omega, bd _ f0⟩, ⟨by omega, bd _ f⟩, ⟨by omega, bd _ f'⟩⟩)
        simp at this; omega
      refine ⟨max c0 c, ?_, by omega, by omega, fun d d1 d2 =>
        ⟨fun k => third d d1 d2 (Or.inl k), fun k => third d d1 d2 (Or.inr k)⟩⟩
      by_cases o : c0 ≤ c
      · rw [Nat.max_eq_right o]; exact f
      · rw [Nat.max_eq_left (by omega)]; exact f0
    · refine ⟨c0, f0, c2, by omega, fun c d1 d2 => ⟨fun k => e ⟨c, Or.inl k, ?_⟩,
        fun k => e ⟨c, Or.inr k, ?_⟩⟩⟩ <;> omega
  have three : ∀ r c, F r c → 2 ≤ c → c + 1 ≤ n → x ≤ c + L + 1 → c ≤ x + 4*L →
      3 ≤ cw n F x (5*L) r := fun r c f a1 a2 a3 a4 =>
    cw_ge [c-1, c, c+1] (by simp; omega) (by
      simpa using ⟨⟨by omega, h.bLeft f a1⟩, ⟨by omega, h.bSelf f⟩, ⟨by omega, h.bRight f a2⟩⟩)
  rcases fp with f | f
  · have ip := h.inside f
    have r := h.ray (j2-j1) j2 p f (by omega) (by omega) fun c a1 a2 => gap c a1 (by omega)
    rw [show j2-(j2-j1) = j1 by omega] at r
    have := three _ _ r (by omega) (by omega) (by omega) (by omega)
    omega
  · have ip := h.inside f
    have r := h.rayDown (j4-(j2+1)) j2 p f (by omega) (by omega) fun c a1 a2 => gap c a1 (by omega)
    rw [show j2+1+(j4-(j2+1)) = j4 by omega] at r
    have := three _ _ r (by omega) (by omega) (by omega) (by omega)
    omega

theorem Fort.four (h : Fort n F) {a L x y : Nat} (h40 : 40 ≤ L) (h12 : 12*L ≤ n)
    (hL : a + L ≤ n) (b : Band n F y x) (y1 : a < y) (y2 : y ≤ a + L)
    {j1 j2 j3 j4 : Nat} (l0 : a < j1) (l1 : j1 < j2) (l2 : j2 < j3) (l3 : j3 < j4)
    (l4 : j4 ≤ a + L) (s1 : cw n F x (5*L) j1 ≤ 2) (s2 : cw n F x (5*L) j2 ≤ 2)
    (s4 : cw n F x (5*L) j4 ≤ 2) : False := by
  have bx := b.1
  by_cases hx : 2*x ≤ n + 1
  · exact h.four_half h40 h12 hL b y1 y2 hx l0 l1 l2 l3 l4 s1 s2 s4
  · refine h.flipC.four_half (x := n+1-x) h40 h12 hL ?_ y1 y2 (by omega) l0 l1 l2 l3 l4 ?_ ?_ ?_
    · rw [band_flipC (by omega) (by omega), show n+1-(n+1-x) = x by omega]; exact b
    · rw [cw_flipC (by omega)]; exact s1
    · rw [cw_flipC (by omega)]; exact s2
    · rw [cw_flipC (by omega)]; exact s4

/-- k indices 1 ≤ i₁ < … < i_k ≤ m with f ≤ 2 -/
def Thin (f : Nat → Nat) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, m => ∃ i, 1 ≤ i ∧ i ≤ m ∧ f i ≤ 2 ∧ Thin f k (i-1)

theorem thin_sum (f : Nat → Nat) (L : Nat) (h : ∀ i, 1 ≤ i → i ≤ L → 1 ≤ f i) :
    ∀ k, 3*L ≤ sm L f + 2*k ∨ Thin f (k+1) L := by
  induction L with
  | zero => intro k; exact Or.inl (by omega)
  | succ L ih =>
    have ih := ih fun i a b => h i a (by omega)
    have p := h (L+1) (by omega) (by omega)
    intro k
    simp only [sm]
    by_cases c : 3 ≤ f (L+1)
    · rcases ih k with x | ⟨i, a, b, d⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨i, a, by omega, d⟩
    · cases k with
      | zero => exact Or.inr ⟨L+1, by omega, by omega, by omega, trivial⟩
      | succ k =>
        rcases ih k with x | x
        · exact Or.inl (by omega)
        · exact Or.inr ⟨L+1, by omega, by omega, by omega, x⟩

theorem Fort.window (h : Fort n F) {a L x y : Nat} (h40 : 40 ≤ L) (h12 : 12*L ≤ n)
    (hL : a + L ≤ n) (b : Band n F y x) (y1 : a < y) (y2 : y ≤ a + L) :
    3*L ≤ sm L (fun i => cw n F x (5*L) (a+i)) + 6 := by
  have one : ∀ i, 1 ≤ i → i ≤ L → 1 ≤ cw n F x (5*L) (a+i) := fun i i1 i2 => by
    by_cases e : i + 1 ≤ L
    · obtain ⟨c, f, c1, c2⟩ := h.pairNear hL b y1 y2 (j := a+i) (by omega) (by omega)
      have : Band n F (a+i) c := by
        rcases f with f | f
        · exact h.bSelf f
        · exact h.bUp f (by omega)
      exact cw_ge [c] (by simp) (by simpa using ⟨by omega, this⟩)
    · obtain ⟨c, f, c1, c2⟩ := h.pairNear hL b y1 y2 (j := a+i-1) (by omega) (by omega)
      rw [show a+i-1+1 = a+i by omega] at f
      have : Band n F (a+i) c := by
        rcases f with f | f
        · have := h.bDown f (by omega); rwa [show a+i-1+1 = a+i by omega] at this
        · exact h.bSelf f
      exact cw_ge [c] (by simp) (by simpa using ⟨by omega, this⟩)
  rcases thin_sum _ L one 3 with r | ⟨i4, _, a4, s4, i3, _, a3, _, i2, _, a2, s2, i1, b1, a1, s1, _⟩
  · omega
  · exact (h.four h40 h12 hL b y1 y2 (j1 := a+i1) (j2 := a+i2) (j3 := a+i3) (j4 := a+i4)
      (by omega) (by omega) (by omega) (by omega) (by omega) s1 s2 s4).elim

end Pmu
