module

public import P.M51580

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w598954

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def v121055 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  v489398 D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem v085294 (D : ℕ) (q : k[X]) : (v121055 γ D q).natDegree ≤ D :=
  w012706 D q natDegree_linear_le natDegree_linear_le

theorem w834773 (D : ℕ) (q : k[X]) (x y : A) : v489398 D (v121055 γ D q) x y =
    v489398 D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [v121055, w525200 D q natDegree_linear_le natDegree_linear_le, w345397, w345397]

theorem v786677 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : v121055 γ' D (v121055 γ D q) = v121055 (γ * γ') D q := by
  rw [v121055, w834773, v121055]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem w452413 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 1 D q = q := by
  simpa [v121055] using w531059 hq

theorem w363322 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 γ⁻¹ D (v121055 γ D q) = q := by
  rw [v786677, mul_inv_cancel, w452413 hq]

theorem v041669 (D : ℕ) : v121055 γ D 0 = 0 := by
  simp [v121055, v489398]

theorem v876833 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← w363322 γ hq, h, v041669], fun h => h ▸ v041669 γ D⟩

theorem v632199 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    v121055 γ (D + E) (p * q) = v121055 γ D p * v121055 γ E q := w097526 hp hq _ _

theorem v183181 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : v121055 γ n (L ^ n) = v121055 γ 1 L ^ n := w327504 hL n _ _

theorem w919204 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    w465446 l (v121055 γ D f) (v121055 γ D g) = v121055 γ D (w465446 l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [w465446, OnePoint.elim_some, v121055, w932369, w324617, algebraMap_eq]

theorem w480303 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem w555239 (s : OnePoint k) : w322294 s ≠ 0 ∨ w978985 s ≠ 0 := by
  cases s <;> simp [w322294, w978985]

variable [DecidableEq k]

theorem w763520 (s : OnePoint k) :
    γ • s = v455516 (γ 1 0 * w322294 s + γ 1 1 * w978985 s) (γ 0 0 * w322294 s + γ 0 1 * w978985 s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [v455516, w322294, w978985]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [v455516, w322294, w978985]

theorem w878164 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • v455516 x y = v455516 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := w606654 h
  rw [w763520, ← v335169 hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem w250734 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (v121055 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := w606654 (w480303 γ (w555239 s)).symm
  rw [← w763520] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, w834773, val, ← w921783, ← hx, ← hy]
  rfl

theorem w061017 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ v121055 γ 1 (v957874 (γ • b)) = C c * v957874 b := by
  obtain ⟨c, -, hc⟩ := w250734 γ b
  obtain ⟨e, he⟩ := w691135 (v085294 γ 1 (v957874 (γ • b))) (by rw [hc, w648389, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, v876833 γ (w949625 _)] at he
  exact w197641 _ he

theorem w397996 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    w698702 (γ • b) D q ≤ w698702 b D (v121055 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (w866146 hq h₀).mp (le_refl (w698702 (γ • b) D q))
  obtain ⟨c, -, hc⟩ := w061017 γ b
  generalize w698702 (γ • b) D q = m at hD hqr
  rw [w866146 (v085294 γ D q) ((v876833 γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * v121055 γ E r, hD, (natDegree_C_mul_le _ _).trans (v085294 γ E r), ?_⟩
  rw [hqr, hD, v632199 γ (w098780 (w949625 _) m) hr, v183181 γ (w949625 _), hc,
    C_pow]
  ring

theorem w417062 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    w698702 b D (v121055 γ D q) = w698702 (γ • b) D q := by
  refine le_antisymm ?_ (w397996 γ b hq h₀)
  have h := w397996 γ⁻¹ (γ • b) (v085294 γ D q) ((v876833 γ hq).not.mpr h₀)
  rwa [inv_smul_smul, w363322 γ hq] at h

theorem w024017 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (w555703 f g) (v121055 γ (w555703 f g) f) s ≠ 0 ∨ val (w555703 f g) (v121055 γ (w555703 f g) g) s ≠ 0 := by
  obtain ⟨c, hc, w107972⟩ := w250734 γ s
  rw [w107972, w107972]
  exact (w570510 h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem w662080 {f g : k[X]} (h : IsCoprime f g) :
    w555703 (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) = w555703 f g :=
  w892399 (v085294 _ _ _) (v085294 _ _ _) (w024017 γ h _)

theorem w441884 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, w745081⟩ := w061017 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at w745081
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := w555703 u v + w555703 f g
  have w096180 : v121055 γ (w555703 u v) u * v121055 γ (w555703 f g) f + v121055 γ (w555703 u v) v * v121055 γ (w555703 f g) g =
      (C c * v957874 s) ^ n := by
    rw [← v632199 γ (w498229 u v) (w498229 f g),
      ← v632199 γ (w478139 u v) (w478139 f g), ← w745081,
      ← v183181 γ (w949625 _), v121055, v121055, ← w964112, huv]
    simp [v121055, v957874, n]
  have w073250 : ∀ q : k[X], val (w555703 f g) (v121055 γ (w555703 f g) q) s ≠ 0 →
      IsCoprime ((C c * v957874 s) ^ n) (v121055 γ (w555703 f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (w756280 (v085294 _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * v957874 s) ^ n := w096180 ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases w024017 γ h s with hs | hs
  · exact (w073250 f hs).isUnit_of_dvd' hz hf
  · exact (w073250 g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem w401240 (l : OnePoint k) (f g : k[X]) : (w465446 l f g).natDegree ≤ w555703 f g := by
  cases l with
  | infty => exact w498229 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (w478139 f g) ((natDegree_C_mul_le _ _).trans (w498229 f g)))

theorem w374275 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    w161648 a b l (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) = w161648 a (γ • b) l f g := by
  rw [w161648, w161648, w662080 γ h, w919204]
  by_cases h₀ : w465446 l f g = 0
  · simp [v041669, h₀]
  · simp [v876833 γ (w401240 l f g), h₀, w417062 γ b (w401240 l f g) h₀]

theorem w535760 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    w689577 (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) s = w689577 f g (γ • s) := by
  obtain ⟨c, hc, w107972⟩ := w250734 γ s
  rw [w354358, w354358, w662080 γ h, w107972, w107972, v335169 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem w168609 (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, w964112, w324617, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem w000207 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ w555703 f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (w478139 f g))
    ((natDegree_C_mul_le _ _).trans (w498229 f g))

omit [DecidableEq k] in
theorem w635759 {f g : k[X]} (h : IsCoprime f g) :
    w555703 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = w555703 f g := by
  refine w892399 (w000207 _ _ f g) (w000207 _ _ f g) ?_
  rw [w168609, w168609]
  exact (w480303 γ (w570510 h _).symm).symm

omit [DecidableEq k] in
theorem w188689 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have w681963 : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * w681963⟩

theorem w269600 (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    w465446 (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * w465446 l f g := by
  obtain ⟨c, hc, w745081⟩ := w061017 γ l
  refine ⟨c, hc, ?_⟩
  have h := w834773 γ 1 (v957874 (γ • l)) g f
  rw [w745081, w324617, algebraMap_eq] at h
  rw [w845022, w845022, h]

theorem w094110 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    w161648 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = w161648 a b l f g := by
  obtain ⟨c, hc, hl⟩ := w269600 γ l f g
  by_cases h₀ : w465446 l f g = 0 <;> simp [w161648, w635759 γ h, hl, w282397 b _ hc, hc, h₀]

theorem w057207 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    w689577 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • w689577 f g s := by
  rw [w354358, w354358, w635759 γ h, w168609, w168609, w878164 γ (w570510 h s)]

end w357961.w080701.w598954
