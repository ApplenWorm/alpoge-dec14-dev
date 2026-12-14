module

public import P.M80790

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w874080

variable {k : Type} [Field k] {ι : Type}

structure w380327 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  w287158 : x.natDegree ≤ D
  w738747 : y.natDegree ≤ D
  w684590 : ∀ v ∈ N, w929671 (b v) D (m v) (w465446 (l v) x y)

def w520039 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem w839803 (l : OnePoint k) (c x y : k[X]) : w465446 l (c * x) (c * y) = c * w465446 l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem w919204 (l : OnePoint k) (x y x' y' : k[X]) :
    w465446 l (x - x') (y - y') = w465446 l x y - w465446 l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem w207735 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (w465446 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem w107736 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (w520039 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem v232785 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = w520039 l x y * w465446 l x' y' - w465446 l x y * w520039 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem w344340 {n : ι → ℕ} : w590808 n N b l D x y ↔ w380327 (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v w573381 => (w454966 (w207735 _ h.1 h.2.1)).2 (h.2.2 v w573381)⟩,
    fun h => ⟨h.w287158, h.w738747, fun v w573381 => (w454966 (w207735 _ h.w287158 h.w738747)).1 (h.w684590 v w573381)⟩⟩

theorem w380327.v231836 (h : w380327 m N b l D x y) (v : ι) : (w465446 (l v) x y).natDegree ≤ D := w207735 _ h.w287158 h.w738747

theorem w380327.mul {m' : ι → ℕ} (h : w380327 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, w929671 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    w380327 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.w287158), natDegree_mul_le.trans (add_le_add hc h.w738747), fun v w573381 => by
    rw [w839803]
    exact (w929671.mul hc (h.v231836 v) (he v w573381) (h.w684590 v w573381)).mono (hm v w573381)⟩

theorem w380327.v338785 (h : w380327 m N b l D x y) (a : k) : w380327 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.w287158, (natDegree_C_mul_le _ _).trans h.w738747, fun v w573381 => by
    rw [w839803]
    exact (h.w684590 v w573381).v338785 a⟩

theorem w380327.v121055 (h : w380327 m N b l D x y) (h' : w380327 m N b l D x' y') : w380327 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.w287158 h'.w287158), (natDegree_sub_le _ _).trans (max_le h.w738747 h'.w738747),
    fun v w573381 => by
      rw [w919204]
      exact (h.w684590 v w573381).v121055 (h'.w684590 v w573381)⟩

theorem w380327.w246030 (hb : Set.InjOn b N) (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = w008604 m N b * r := by
  refine w803581 m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.w287158 h'.w738747)) (natDegree_mul_le.trans (add_le_add h.w738747 h'.w287158))))
    fun v w573381 => ?_
  rw [v232785 (l v)]
  refine w929671.v121055 ?_ ?_
  · simpa using w929671.mul (w107736 (l v) h.w287158 h.w738747) (h'.v231836 v) (w606123 _ _ _) (h'.w684590 v w573381)
  · exact w929671.mul (m' := 0) (h.v231836 v) (w107736 (l v) h'.w287158 h'.w738747) (h.w684590 v w573381) (w606123 _ _ _)

theorem w380327.v812981 (hb : Set.InjOn b N) (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.w246030 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem w380327.v310850 (h : w380327 m N b l D x y) (w573381 : w929671 (b v) D (m v + 1) (w465446 (l v) x y)) :
    w380327 (m + Pi.single v 1) N b l D x y :=
  ⟨h.w287158, h.w738747, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using w573381
    · simpa [e] using h.w684590 w hw⟩

theorem w380327.w230487 (h : w380327 m N b l D x y) (v : ι) :
    w380327 (m + Pi.single v 1) N b l (1 + D) (v957874 (b v) * x) (v957874 (b v) * y) := by
  refine h.mul (w456052 (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using w674039 (b w) 1
  · simpa [e] using w606123 _ _ _

theorem w380327.v791119 (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (w573381 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ w380327 (m + Pi.single v 1) N b l E z w ∧
      w380327 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : v957874 (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (w848436 _).ne_zero hd
  by_cases hx : w929671 (b v) D (m v + 1) (w465446 (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.v310850 hx, h'.w230487 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : w380327 m N b l (e + D) (w310061 (b v) e * x) (w310061 (b v) e * y) :=
      h.mul (w288393 _ _) (e := 0) (fun w _ => w606123 _ _ _) fun w _ => by simp
    have hu' : ¬ w929671 (b v) (e + D) (m v + 1) (w465446 (l v) (w310061 (b v) e * x) (w310061 (b v) e * y)) := by
      rwa [w839803, w929671, w308255 _ (w288393 _ _) (h.v231836 v), w299665, one_mul]
    obtain ⟨a, ha⟩ := (hu.w684590 v w573381).v294428 (h'.w684590 v w573381) hu'
    rw [← w839803, ← w919204] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.w230487 v, (h'.v121055 (hu.v338785 a)).v310850 ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem w380327.order (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ w380327 m N b l E z w ∧ w380327 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem w149267 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ w380327 m N b l D x y ∧ w380327 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v w573381 => ?_⟩, ⟨by simp, by simp, fun v w573381 => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v w573381]
      exact w606123 _ _ _
  | succ s ih =>
    obtain ⟨v, w573381, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', w573381] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', w113447⟩ := h.v791119 h' hD hd w573381
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' w113447
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem v059528 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ w380327 m N b l D x y ∧ w380327 m N b l D' x' y' ∧
      x * y' - y * x' = w008604 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := w149267 m N b l
  obtain ⟨e, r, he, hr, w557112⟩ := h.w246030 hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [w557112, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.v338785 _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = w008604 m N b * C (c * c⁻¹) := by rw [w557112, C_mul]; ring
    _ = w008604 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end w357961.w080701.w874080
