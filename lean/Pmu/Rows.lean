/- Forts row by row: propagation, extreme columns, and 3L-2 band sites in L rows. -/
import Pmu.Fort
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

theorem Fort.flipC (h : Fort n F) : Fort n fun i j => F i (n+1-j) := by
  have e1 : ∀ {j}, 1 ≤ j → j ≤ n → n+1-(j-1) = n+1-j+1 := by omega
  have e2 : ∀ j, n+1-(j+1) = n+1-j-1 := by omega
  refine ⟨fun f => by have := h.inside f; omega, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, j, f⟩ := h.some
    have := h.inside f
    exact ⟨i, n+1-j, by rw [show n+1-(n+1-j) = j by omega]; exact f⟩
  all_goals
    intro i j a b c d f g
    simp only [e1 c d, e2] at f g ⊢
  · rcases h.up a b (by omega) (by omega) f g with x | x | x
    · exact Or.inl x
    · exact Or.inr (Or.inr x)
    · exact Or.inr (Or.inl x)
  · rcases h.down a b (by omega) (by omega) f g with x | x | x
    · exact Or.inl x
    · exact Or.inr (Or.inr x)
    · exact Or.inr (Or.inl x)
  · exact h.right a b (by omega) (by omega) f g
  · exact h.left a b (by omega) (by omega) f g

theorem Fort.flipR (h : Fort n F) : Fort n fun i j => F (n+1-i) j := by
  have e1 : ∀ {j}, 1 ≤ j → j ≤ n → n+1-(j-1) = n+1-j+1 := by omega
  have e2 : ∀ j, n+1-(j+1) = n+1-j-1 := by omega
  refine ⟨fun f => by have := h.inside f; omega, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, j, f⟩ := h.some
    have := h.inside f
    exact ⟨n+1-i, j, by rw [show n+1-(n+1-i) = i by omega]; exact f⟩
  all_goals
    intro i j a b c d f g
    simp only [e1 a b, e2] at f g ⊢
  · exact h.down (by omega) (by omega) c d f g
  · exact h.up (by omega) (by omega) c d f g
  · rcases h.left (by omega) (by omega) c d f g with x | x | x
    · exact Or.inl x
    · exact Or.inr (Or.inr x)
    · exact Or.inr (Or.inl x)
  · rcases h.right (by omega) (by omega) c d f g with x | x | x
    · exact Or.inl x
    · exact Or.inr (Or.inr x)
    · exact Or.inr (Or.inl x)

theorem band_flipC {i j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ n) :
    Band n (fun i j => F i (n+1-j)) i j ↔ Band n F i (n+1-j) := by
  have e1 : n+1-(j-1) = n+1-j+1 := by omega
  have e2 : n+1-(j+1) = n+1-j-1 := by omega
  unfold Band; simp only [e1, e2]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨by omega, ?_⟩
    rcases h with h | h | h | h | h <;> simp [h]
  · rintro ⟨b, h⟩
    refine ⟨by omega, ?_⟩
    rcases h with h | h | h | h | h <;> simp [h]

theorem band_flipR {i j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    Band n (fun i j => F (n+1-i) j) i j ↔ Band n F (n+1-i) j := by
  have e1 : n+1-(i-1) = n+1-i+1 := by omega
  have e2 : n+1-(i+1) = n+1-i-1 := by omega
  unfold Band; simp only [e1, e2]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨by omega, ?_⟩
    rcases h with h | h | h | h | h <;> simp [h]
  · rintro ⟨b, h⟩
    refine ⟨by omega, ?_⟩
    rcases h with h | h | h | h | h <;> simp [h]

/-- a fort site forces one in the next row or the one after -/
theorem Fort.incDown (h : Fort n F) {i c : Nat} (f : F i c) (hi : i + 1 ≤ n) :
    F (i+1) (c-1) ∨ F (i+1) c ∨ F (i+1) (c+1) ∨ F (i+2) c := by
  have b := h.inside f
  by_cases g : F (i+1) c
  · exact Or.inr (Or.inl g)
  · rcases h.up (i := i+1) (by omega) hi b.2.2.1 b.2.2.2 g f with x | x | x
    · exact Or.inr (Or.inr (Or.inr x))
    · exact Or.inl x
    · exact Or.inr (Or.inr (Or.inl x))

theorem Fort.incUp (h : Fort n F) {i c : Nat} (f : F (i+1) c) (hi : 1 ≤ i) :
    F i (c-1) ∨ F i c ∨ F i (c+1) ∨ F (i-1) c := by
  have b := h.inside f
  by_cases g : F i c
  · exact Or.inr (Or.inl g)
  · rcases h.down hi (by omega) b.2.2.1 b.2.2.2 g f with x | x | x
    · exact Or.inr (Or.inr (Or.inr x))
    · exact Or.inl x
    · exact Or.inr (Or.inr (Or.inl x))

/-- two consecutive rows cannot both miss the fort -/
theorem Fort.pair (h : Fort n F) {i : Nat} (hi : i ≤ n) : ∃ c, F i c ∨ F (i+1) c := by
  refine Classical.byContradiction fun no => ?_
  have e : ∀ c, ¬F i c ∧ ¬F (i+1) c := fun c =>
    ⟨fun x => no ⟨c, Or.inl x⟩, fun x => no ⟨c, Or.inr x⟩⟩
  have down : ∀ m c, ¬F (i+m) c ∧ ¬F (i+m+1) c := by
    intro m
    induction m with
    | zero => exact e
    | succ m ih =>
      refine fun c => ⟨(ih c).2, fun f => ?_⟩
      rcases h.incUp (i := i+m+1) f (by omega) with x | x | x | x
      · exact (ih _).2 x
      · exact (ih _).2 x
      · exact (ih _).2 x
      · exact (ih _).1 x
  have up : ∀ m, m ≤ i → ∀ c, ¬F (i-m) c ∧ ¬F (i-m+1) c := by
    intro m
    induction m with
    | zero => exact fun _ => e
    | succ m ih =>
      intro hm c
      have ih := ih (by omega)
      have e1 : i - (m+1) + 1 = i - m := by omega
      refine ⟨fun f => ?_, by rw [e1]; exact (ih c).1⟩
      have := h.incDown f (by omega)
      have e2 : i - (m+1) + 2 = i - m + 1 := by omega
      rw [e1, e2] at this
      rcases this with x | x | x | x
      · exact (ih _).1 x
      · exact (ih _).1 x
      · exact (ih _).1 x
      · exact (ih _).2 x
  obtain ⟨r, c, f⟩ := h.some
  by_cases hr : r ≤ i
  · have := (up (i-r) (by omega) c).1
    rw [show i - (i-r) = r by omega] at this; exact this f
  · have := (down (r-i) c).1
    rw [show i + (r-i) = r by omega] at this; exact this f

theorem exists_max {P : Nat → Prop} (n : Nat) (h : ∃ x, P x) (b : ∀ x, P x → x ≤ n) :
    ∃ m, P m ∧ ∀ x, P x → x ≤ m := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun y hy => by have := b y hy; omega⟩
  | succ n ih =>
    by_cases c : P (n+1)
    · exact ⟨_, c, b⟩
    · refine ih fun x hx => ?_
      have := b x hx
      have : x ≠ n+1 := fun e => c (e ▸ hx)
      omega

theorem exists_min {P : Nat → Prop} (h : ∃ x, P x) : ∃ m, P m ∧ ∀ x, P x → m ≤ x := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases c : ∃ y, y < x ∧ P y
    · obtain ⟨y, hy, py⟩ := c; exact ih y hy py
    · exact ⟨x, hx, fun y py => Nat.le_of_not_lt fun l => c ⟨y, l, py⟩⟩

/-- rightmost column of rows i, i+1 in the upper row -/
theorem Fort.travel (h : Fort n F) : ∀ i p, F i p →
    (∀ q, p < q → ¬F i q ∧ ¬F (i+1) q) → n + 1 ≤ p + i := by
  intro i
  induction i with
  | zero => intro p f; have := h.inside f; omega
  | succ i ih =>
    intro p f hq
    have b := h.inside f
    by_cases c : p = n
    · omega
    · have g : F i (p+1) := by
        rcases h.left (j := p+1) b.1 b.2.1 (by omega) (by omega) (hq (p+1) (by omega)).1 f
          with x | x | x
        · exact ((hq (p+2) (by omega)).1 x).elim
        · exact x
        · exact ((hq (p+1) (by omega)).2 x).elim
      have := ih (p+1) g fun q l => ⟨fun x => ?_, (hq q (by omega)).1⟩
      · omega
      · rcases h.incDown x (by omega) with y | y | y | y
        · exact (hq _ (by omega)).1 y
        · exact (hq _ (by omega)).1 y
        · exact (hq _ (by omega)).1 y
        · exact (hq _ (by omega)).2 y

theorem Fort.travelL (h : Fort n F) (i p : Nat) (f : F i p)
    (hq : ∀ q, q < p → ¬F i q ∧ ¬F (i+1) q) : p ≤ i := by
  have b := h.inside f
  have := h.flipC.travel i (n+1-p) (by
    show F i (n+1-(n+1-p)); rw [show n+1-(n+1-p) = p by omega]; exact f)
    fun q l => hq (n+1-q) (by omega)
  omega

theorem Fort.pairMax (h : Fort n F) {i : Nat} (hi : i ≤ n) :
    ∃ p, (F i p ∧ n + 1 ≤ p + i ∨ F (i+1) p ∧ i + 1 ≤ p) ∧ ∀ q, F i q ∨ F (i+1) q → q ≤ p := by
  obtain ⟨p, f, m⟩ := exists_max n (h.pair hi) fun x hx => by
    rcases hx with x | x <;> have := h.inside x <;> omega
  refine ⟨p, ?_, m⟩
  have m' : ∀ q, p < q → ¬F i q ∧ ¬F (i+1) q := fun q l =>
    ⟨fun x => by have := m q (Or.inl x); omega, fun x => by have := m q (Or.inr x); omega⟩
  rcases f with f | f
  · exact Or.inl ⟨f, h.travel i p f m'⟩
  · have b := h.inside f
    refine Or.inr ⟨f, ?_⟩
    have := h.flipR.travel (n-i) p (by
      show F (n+1-(n-i)) p
      rw [show n+1-(n-i) = i+1 by omega]; exact f) fun q l => by
        rw [show n+1-(n-i) = i+1 by omega, show n+1-(n-i+1) = i by omega]
        exact ⟨(m' q l).2, (m' q l).1⟩
    omega

theorem Fort.pairMin (h : Fort n F) {i : Nat} (hi : i ≤ n) :
    ∃ p, (F i p ∧ p ≤ i ∨ F (i+1) p ∧ p + i ≤ n) ∧ ∀ q, F i q ∨ F (i+1) q → p ≤ q := by
  obtain ⟨p, f, m⟩ := h.flipC.pairMax hi
  refine ⟨n+1-p, ?_, fun q hq => ?_⟩
  · rcases f with ⟨f, l⟩ | ⟨f, l⟩ <;> have b := h.inside f
    · exact Or.inl ⟨f, by omega⟩
    · exact Or.inr ⟨f, by omega⟩
  · have b : q ≤ n := by rcases hq with x | x <;> exact (h.inside x).2.2.2
    have := m (n+1-q) (by simp only [show n+1-(n+1-q) = q by omega]; exact hq)
    omega

/-- number of band sites in row i -/
noncomputable def rc (n : Nat) (F : Nat → Nat → Prop) (i : Nat) : Nat :=
  sm n fun j => on (Band n F i j) 1

theorem rc_ge {i : Nat} (l : List Nat) (nd : l.Nodup) (h : ∀ x ∈ l, Band n F i x) :
    l.length ≤ rc n F i := by
  refine Nat.le_trans ?_ (sm_list (fun j => on (Band n F i j) 1) l nd fun x hx => (h x hx).1.2.2)
  have : l.map (fun j => on (Band n F i j) 1) = l.map fun _ => 1 :=
    List.map_congr_left fun x hx => on_pos (h x hx) 1
  rw [this]
  clear this nd h
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem rc_flipC (i : Nat) : rc n (fun i j => F i (n+1-j)) i = rc n F i := by
  unfold rc
  rw [← sm_reflect n fun j => on (Band n F i j) 1]
  exact sm_congr fun j a b => on_congr (band_flipC a b) 1

theorem Fort.bSelf (h : Fort n F) {i c : Nat} (f : F i c) : Band n F i c :=
  ⟨h.inside f, Or.inl f⟩
theorem Fort.bDown (h : Fort n F) {i c : Nat} (f : F i c) (hi : i+1 ≤ n) : Band n F (i+1) c :=
  ⟨by have := h.inside f; omega, Or.inr (Or.inl f)⟩
theorem Fort.bUp (h : Fort n F) {i c : Nat} (f : F (i+1) c) (hi : 1 ≤ i) : Band n F i c :=
  ⟨by have := h.inside f; omega, Or.inr (Or.inr (Or.inl f))⟩
theorem Fort.bRight (h : Fort n F) {i c : Nat} (f : F i c) (hc : c+1 ≤ n) : Band n F i (c+1) :=
  ⟨by have := h.inside f; omega, Or.inr (Or.inr (Or.inr (Or.inl f)))⟩
theorem Fort.bLeft (h : Fort n F) {i c : Nat} (f : F i c) (hc : 2 ≤ c) : Band n F i (c-1) :=
  ⟨by have := h.inside f; omega,
    Or.inr (Or.inr (Or.inr (Or.inr (by rw [Nat.sub_add_cancel (by omega)]; exact f))))⟩

theorem Fort.rc_pos (h : Fort n F) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : 1 ≤ rc n F i := by
  obtain ⟨c, f⟩ := h.pair (i := i-1) (by omega)
  have : Band n F i c := by
    rcases f with f | f
    · have := h.bDown f (by omega); rwa [Nat.sub_add_cancel h1] at this
    · rw [Nat.sub_add_cancel h1] at f; exact h.bSelf f
  exact rc_ge [c] (by simp) (by simpa using this)

theorem Fort.rc_two (h : Fort n F) (hn : 2 ≤ n) {i c : Nat} (f : F i c) : 2 ≤ rc n F i := by
  have b := h.inside f
  by_cases hc : c + 1 ≤ n
  · exact rc_ge [c, c+1] (by simp) (by simpa using ⟨h.bSelf f, h.bRight f hc⟩)
  · exact rc_ge [c-1, c] (by simp; omega) (by simpa using ⟨h.bLeft f (by omega), h.bSelf f⟩)

theorem Fort.rc_first (h : Fort n F) (hn : 2 ≤ n) : 2 ≤ rc n F 1 := by
  obtain ⟨c, f⟩ := h.pair (Nat.zero_le n)
  rcases f with f | f
  · have := h.inside f; omega
  · exact h.rc_two hn f

theorem Fort.rc_last (h : Fort n F) (hn : 2 ≤ n) : 2 ≤ rc n F n := by
  obtain ⟨c, f⟩ := h.pair (Nat.le_refl n)
  rcases f with f | f
  · exact h.rc_two hn f
  · have := h.inside f; omega

theorem Fort.wide3 (h : Fort n F) {i q p : Nat} (f : F i q) (g : F i p) (l : q + 2 ≤ p) :
    3 ≤ rc n F i := by
  have b := h.inside g
  exact rc_ge [q, q+1, p] (by simp; omega)
    (by simpa using ⟨h.bSelf f, h.bRight f (by omega), h.bSelf g⟩)

theorem Fort.wide4 (h : Fort n F) (hn : 4 ≤ n) {i q p : Nat} (f : F i q) (g : F i p)
    (l : q + 2 ≤ p) : 4 ≤ rc n F i := by
  have b := h.inside f
  have b' := h.inside g
  by_cases c : q + 3 ≤ p
  · exact rc_ge [q, q+1, p-1, p] (by simp; omega)
      (by simpa using ⟨h.bSelf f, h.bRight f (by omega), h.bLeft g (by omega), h.bSelf g⟩)
  · by_cases d : 2 ≤ q
    · exact rc_ge [q-1, q, q+1, p] (by simp; omega)
        (by simpa using ⟨h.bLeft f d, h.bSelf f, h.bRight f (by omega), h.bSelf g⟩)
    · exact rc_ge [q, q+1, p, p+1] (by simp; omega)
        (by simpa using ⟨h.bSelf f, h.bRight f (by omega), h.bSelf g, h.bRight g (by omega)⟩)

/-- an interior row with at most two band sites has no fort site in column 1 … -/
theorem Fort.thin_one (h : Fort n F) {i : Nat} (h1 : 2 ≤ i) (h2 : i + 1 ≤ n)
    (t : rc n F i ≤ 2) : ¬F i 1 := by
  intro f
  have small : ∀ c, Band n F i c → c ≤ 2 := fun c hc => by
    refine Classical.byContradiction fun g => ?_
    have := rc_ge (n := n) (F := F) (i := i) [1, 2, c] (by simp; omega)
      (by simpa using ⟨h.bSelf f, h.bRight f (by omega), hc⟩)
    simp at this; omega
  have small2 : ∀ c, F i c → c ≤ 1 := fun c hc => by
    have b := h.inside hc
    refine Classical.byContradiction fun g => ?_
    have := small c (h.bSelf hc)
    have := small _ (h.bRight hc (by omega))
    omega
  obtain ⟨p, a, _⟩ := h.pairMax (i := i-1) (by omega)
  have e : i - 1 + 1 = i := by omega
  rw [e] at a
  rcases a with ⟨g, l⟩ | ⟨g, l⟩
  · have := h.bDown g (by omega)
    rw [e] at this
    have := small p this; omega
  · have := small2 p g; omega

/-- … hence none at all, and the two adjacent rows have two fort sites at distance ≥ 2 -/
theorem Fort.thin (h : Fort n F) {i : Nat} (h1 : 2 ≤ i) (h2 : i + 1 ≤ n) (t : rc n F i ≤ 2) :
    (∀ c, ¬F i c) ∧ ∃ q p, q + 2 ≤ p ∧ F (i-1) q ∧ F (i-1) p ∧ F (i+1) q ∧ F (i+1) p := by
  have e : i - 1 + 1 = i := by omega
  have emp : ∀ c, ¬F i c := by
    intro c f
    have b := h.inside f
    by_cases c1 : c = 1
    · exact h.thin_one h1 h2 t (c1 ▸ f)
    by_cases cn : c = n
    · refine h.flipC.thin_one h1 h2 (by rw [rc_flipC]; exact t) ?_
      show F i (n+1-1)
      rw [Nat.add_sub_cancel]; exact cn ▸ f
    have := rc_ge (n := n) (F := F) (i := i) [c-1, c, c+1] (by simp; omega)
      (by simpa using ⟨h.bLeft f (by omega), h.bSelf f, h.bRight f (by omega)⟩)
    simp at this; omega
  refine ⟨emp, ?_⟩
  have sd : ∀ {c}, F (i-1) c → F (i+1) c := fun {c} f => by
    have b := h.inside f
    rcases h.up (by omega) (by omega) b.2.2.1 b.2.2.2 (emp c) f with x | x | x
    · exact x
    · exact (emp _ x).elim
    · exact (emp _ x).elim
  have su : ∀ {c}, F (i+1) c → F (i-1) c := fun {c} f => by
    have b := h.inside f
    rcases h.down (by omega) (by omega) b.2.2.1 b.2.2.2 (emp c) f with x | x | x
    · exact x
    · exact (emp _ x).elim
    · exact (emp _ x).elim
  obtain ⟨p, a, m⟩ := h.pairMax (i := i-1) (by omega)
  obtain ⟨p', a', _⟩ := h.pairMax (i := i) (by omega)
  obtain ⟨q, c, _⟩ := h.pairMin (i := i-1) (by omega)
  rw [e] at a c
  rcases a with ⟨g, l⟩ | ⟨g, _⟩
  · rcases a' with ⟨g', _⟩ | ⟨g', l'⟩
    · exact (emp _ g').elim
    · have := m p' (Or.inl (su g'))
      rcases c with ⟨k, l2⟩ | ⟨k, _⟩
      · exact ⟨q, p, by omega, k, g, sd k, sd g⟩
      · exact (emp _ k).elim
  · exact (emp _ g).elim

/-- **Section 6 of the paper**: any L consecutive rows contain at least 3L-2 band sites. -/
theorem Fort.raw (h : Fort n F) (hn : 2 ≤ n) (l L : Nat) (hL : l + L ≤ n) :
    3*L ≤ sm L (fun i => rc n F (l+i)) + 2 := by
  have f1 := h.rc_first hn
  have fn := h.rc_last hn
  have two : ∀ i, 1 ≤ i → i ≤ n → 2 ≤ rc n F i := fun i a b => by
    refine Classical.byContradiction fun c => ?_
    by_cases i1 : i = 1
    · subst i1; omega
    by_cases i2 : i = n
    · subst i2; omega
    obtain ⟨_, q, p, d, g1, g2, _, _⟩ := h.thin (i := i) (by omega) (by omega) (by omega)
    have x := h.bDown g1 (by omega)
    have y := h.bDown g2 (by omega)
    rw [Nat.sub_add_cancel a] at x y
    have := rc_ge (n := n) (F := F) (i := i) [q, p] (by simp; omega) (by simpa using ⟨x, y⟩)
    simp at this; omega
  by_cases n4 : 4 ≤ n
  · have inv : ∀ L, l + L ≤ n → 3*L ≤ sm L (fun i => rc n F (l+i)) + 2 ∧
        (1 ≤ L → 3 ≤ rc n F (l+L) → 3*L ≤ sm L (fun i => rc n F (l+i)) + 1) := by
      intro L
      induction L with
      | zero => intro _; exact ⟨Nat.zero_le _, fun a => by omega⟩
      | succ L ih =>
        intro hl
        have ih := ih (by omega)
        have t := two (l+(L+1)) (by omega) (by omega)
        simp only [sm]
        by_cases L0 : L = 0
        · subst L0; simp only [sm]; omega
        have t0 := two (l+L) (by omega) (by omega)
        by_cases c : 3 ≤ rc n F (l+L)
        · have := ih.2 (by omega) c; omega
        · by_cases d : l + L = 1
          · have : L = 1 := by omega
            subst this
            have l0 : l = 0 := by omega
            subst l0
            have t : 2 ≤ rc n F 2 := t
            show 3*2 ≤ 0 + rc n F 1 + rc n F 2 + 2 ∧
              (1 ≤ 2 → 3 ≤ rc n F 2 → 3*2 ≤ 0 + rc n F 1 + rc n F 2 + 1)
            omega
          · obtain ⟨_, q, p, g, _, _, g1, g2⟩ :=
              h.thin (i := l+L) (by omega) (by omega) (by omega)
            have := h.wide4 n4 g1 g2 g
            rw [Nat.add_assoc] at this
            omega
    exact (inv L hL).1
  · -- sides 2 and 3
    have three : n = 3 → rc n F 2 ≤ 2 → 3 ≤ rc n F 1 ∧ 3 ≤ rc n F 3 := fun e t => by
      obtain ⟨_, q, p, d, g1, g2, g3, g4⟩ := h.thin (i := 2) (by omega) (by omega) t
      exact ⟨h.wide3 g1 g2 d, h.wide3 g3 g4 d⟩
    have t1 := two 1 (by omega) (by omega)
    have t2 := two 2 (by omega) (by omega)
    have cases_n : n = 2 ∨ n = 3 := by omega
    rcases cases_n with rfl | rfl
    · have : L = 0 ∨ L = 1 ∨ (L = 2 ∧ l = 0) := by omega
      rcases this with rfl | rfl | ⟨rfl, rfl⟩
      · omega
      · have := two (l+1) (by omega) (by omega)
        show _ ≤ 0 + rc _ F (l+1) + 2
        omega
      · show _ ≤ 0 + rc 2 F 1 + rc 2 F 2 + 2
        omega
    · have t3 := two 3 (by omega) (by omega)
      have three := three rfl
      have : L = 0 ∨ L = 1 ∨ (L = 2 ∧ l = 0) ∨ (L = 2 ∧ l = 1) ∨ (L = 3 ∧ l = 0) := by omega
      rcases this with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · have := two (l+1) (by omega) (by omega)
        show _ ≤ 0 + rc _ F (l+1) + 2
        omega
      · show _ ≤ 0 + rc 3 F 1 + rc 3 F 2 + 2
        omega
      · show _ ≤ 0 + rc 3 F 2 + rc 3 F 3 + 2
        omega
      · show _ ≤ 0 + rc 3 F 1 + rc 3 F 2 + rc 3 F 3 + 2
        omega

end Pmu
