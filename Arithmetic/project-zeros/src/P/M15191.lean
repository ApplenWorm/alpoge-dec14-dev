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

private theorem w136334 (f g : k[X]) : w465446 OnePoint.infty f g = f := rfl
private theorem w459417 (c : k) (f g : k[X]) : w465446 (c : OnePoint k) f g = g - C c * f := rfl

theorem w839803 (l : OnePoint k) (c x y : k[X]) : w465446 l (c * x) (c * y) = c * w465446 l x y := by
  induction l using OnePoint.rec <;> simp [w136334, w459417]
  ring

theorem w919204 (l : OnePoint k) (x y x' y' : k[X]) :
    w465446 l (x - x') (y - y') = w465446 l x y - w465446 l x' y' := by
  induction l using OnePoint.rec <;> simp [w136334, w459417]
  ring

theorem w207735 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (w465446 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [w136334] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem w107736 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (w520039 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [w520039]

theorem v232785 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = w520039 l x y * w465446 l x' y' - w465446 l x y * w520039 l x' y' := by
  induction l using OnePoint.rec <;> simp [w136334, w459417, w520039] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem w344340 {n : ι → ℕ} : w590808 n N b l D x y ↔ w380327 (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v w573381 => (w454966 (w207735 _ hx hy)).2 (h v w573381)⟩,
    fun h => ⟨h.w287158, h.w738747, fun v w573381 => (w454966 (w207735 _ h.w287158 h.w738747)).1 (h.w684590 v w573381)⟩⟩

theorem w380327.v231836 (h : w380327 m N b l D x y) (v : ι) : (w465446 (l v) x y).natDegree ≤ D :=
  w207735 _ h.w287158 h.w738747

theorem w380327.mul {m' : ι → ℕ} (h : w380327 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, w929671 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    w380327 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.w287158, natDegree_mul_le_of_le hc h.w738747, fun v w573381 => by
    rw [w839803]
    exact (w929671.mul hc (h.v231836 v) (he v w573381) (h.w684590 v w573381)).mono (hm v w573381)⟩

theorem w380327.v338785 (h : w380327 m N b l D x y) (a : k) : w380327 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.w287158, (natDegree_C_mul_le _ _).trans h.w738747, fun v w573381 => by
    rw [w839803]
    exact w929671.v338785 a (h.w684590 v w573381)⟩

theorem w380327.v121055 (h : w380327 m N b l D x y) (h' : w380327 m N b l D x' y') : w380327 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.w287158 h'.w287158), (natDegree_sub_le _ _).trans (max_le h.w738747 h'.w738747),
    fun v w573381 => by rw [w919204]; exact w929671.v121055 (h.w684590 v w573381) (h'.w684590 v w573381)⟩

theorem w380327.w246030 (hb : Set.InjOn b N) (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = w008604 m N b * r := by
  refine w803581 m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.w287158 h'.w738747) (natDegree_mul_le_of_le h.w738747 h'.w287158))) fun v w573381 => ?_
  rw [v232785 (l v) x y x' y']
  exact w929671.v121055 ((w929671.mul (w107736 _ h.w287158 h.w738747) (h'.v231836 v) (w606123 _ _ _) (h'.w684590 v w573381)).mono (by omega))
    ((w929671.mul (h.v231836 v) (w107736 _ h'.w287158 h'.w738747) (h.w684590 v w573381) (w606123 _ _ _)).mono (by omega))

theorem w380327.v812981 (hb : Set.InjOn b N) (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.w246030 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem w380327.v310850 (h : w380327 m N b l D x y) (w573381 : w929671 (b v) D (m v + 1) (w465446 (l v) x y)) :
    w380327 (m + Pi.single v 1) N b l D x y :=
  ⟨h.w287158, h.w738747, fun w hw => by
    rcases eq_or_ne w v with rfl | w713276
    · simpa using w573381
    · simpa [w713276] using h.w684590 w hw⟩

theorem w380327.w230487 (h : w380327 m N b l D x y) (v : ι) :
    w380327 (m + Pi.single v 1) N b l (1 + D) (v957874 (b v) * x) (v957874 (b v) * y) :=
  h.mul (w456052 _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | w713276
    · simpa using w674039 (b w) 1
    · simpa [w713276] using w606123 (b w) 1 (v957874 (b v))) fun w _ => (add_comm (m w) _).le

theorem w380327.v791119 (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (w573381 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ w380327 (m + Pi.single v 1) N b l E z w ∧
      w380327 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : v957874 (b v) ≠ 0 := (w848436 _).ne_zero
  by_cases hp : w929671 (b v) D (m v + 1) (w465446 (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.v310850 hp, h'.w230487 v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (w288393 (b v) e) (fun _ _ => w606123 _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ w929671 (b v) (e + D) (m v + 1) (w465446 (l v) (w310061 (b v) e * x) (w310061 (b v) e * y)) := by
    rwa [w929671, w839803, w308255 _ (w288393 _ _) (h.v231836 v), w299665, one_mul]
  obtain ⟨a, ha⟩ := w929671.v294428 (hu.w684590 v w573381) (h'.w684590 v w573381) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.w230487 v, (h'.v121055 (hu.v338785 a)).v310850 ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [w919204, w839803]

end Step

theorem w380327.order (h : w380327 m N b l D x y) (h' : w380327 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ w380327 m N b l E z w ∧ w380327 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem w149267 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ w380327 m N b l D x y ∧ w380327 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : w380327 m N b l 0 x y :=
      ⟨hx, hy, fun v w573381 => by rw [Finset.sum_eq_zero_iff.1 hs v w573381]; exact w606123 _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, w573381, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', w573381, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', w775185⟩ := h.v791119 h' hD hd w573381
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' w775185
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem v059528 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ w380327 m N b l D x y ∧ w380327 m N b l D' x' y' ∧
      x * y' - y * x' = w008604 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := w149267 m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.w246030 hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.v338785 (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + w008604 m N b * hC⟩

end w357961.w080701.w874080
