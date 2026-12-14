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
  rw [v121055, w525200 _ _ natDegree_linear_le natDegree_linear_le, w345397, w345397]

theorem v786677 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : v121055 γ' D (v121055 γ D q) = v121055 (γ * γ') D q := by
  rw [v121055, w834773, v121055]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem w452413 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 1 D q = q := by
  simpa [v121055] using w531059 hq

theorem w363322 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 γ⁻¹ D (v121055 γ D q) = q := by
  rw [v786677, mul_inv_cancel, w452413 hq]

theorem v041669 (D : ℕ) : v121055 γ D 0 = 0 := by
  show v489398 D 0 _ _ = 0
  simpa using w932369 D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem v876833 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : v121055 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← w363322 γ hq, h, v041669], fun h => h ▸ v041669 γ D⟩

theorem v632199 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    v121055 γ (D + E) (p * q) = v121055 γ D p * v121055 γ E q := w097526 hp hq _ _

theorem v183181 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : v121055 γ n (L ^ n) = v121055 γ 1 L ^ n :=
  w327504 hL n _ _

private theorem w724566 (D : ℕ) (p q : k[X]) : v121055 γ D (p + q) = v121055 γ D p + v121055 γ D q :=
  w964112 _ _ _ _ _

theorem w919204 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    w465446 l (v121055 γ D f) (v121055 γ D g) = v121055 γ D (w465446 l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [w465446, v121055, w932369, w324617, Polynomial.algebraMap_eq]

private theorem w783438 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem w480303 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (w783438 γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (w783438 γ)

theorem w555239 (s : OnePoint k) : w322294 s ≠ 0 ∨ w978985 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [w322294, w978985]

variable [DecidableEq k]

theorem w763520 (s : OnePoint k) :
    γ • s = v455516 (γ 1 0 * w322294 s + γ 1 1 * w978985 s) (γ 0 0 * w322294 s + γ 0 1 * w978985 s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, v455516, w322294, w978985]
  | coe v => simp [OnePoint.smul_some_eq_ite, v455516, w322294, w978985]

theorem w878164 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • v455516 x y = v455516 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := w606654 h
  rw [w763520]
  refine (v335169 hc _ _).symm.trans (congrArg₂ v455516 ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem w250734 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (v121055 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := w606654 (w480303 γ (w555239 s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [w763520]
  unfold val
  rw [w834773, ← w921783, ← ha, ← hb]
  simp

theorem w061017 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ v121055 γ 1 (v957874 (γ • b)) = C c * v957874 b := by
  obtain ⟨c', -, hc'⟩ := w250734 γ b
  obtain ⟨c, hc⟩ := w691135 (v085294 γ 1 _) (by rw [hc', w648389, mul_zero])
  refine ⟨c, fun h0 => w197641 (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, w598954.v876833 γ (w949625 _)] at hc

theorem w397996 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    w698702 (γ • b) D q ≤ w698702 b D (v121055 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (w866146 hq h₀).1 le_rfl
  generalize w698702 (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := w061017 γ b
  subst hD hqr
  refine (w866146 (v085294 γ _ _) (mt (w598954.v876833 γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * v121055 γ E r, rfl, (natDegree_C_mul_le _ _).trans (v085294 γ E r), ?_⟩
  rw [v632199 γ (w098780 (w949625 _) m) hr, v183181 γ (w949625 _),
    hc, mul_pow, ← C_pow]
  ring

theorem w417062 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    w698702 b D (v121055 γ D q) = w698702 (γ • b) D q := by
  have := w397996 γ⁻¹ (γ • b) (v085294 γ D q) (mt (w598954.v876833 γ hq).1 h₀)
  rw [inv_smul_smul, w363322 γ hq] at this
  exact le_antisymm this (w397996 γ b hq h₀)

theorem w024017 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (w555703 f g) (v121055 γ (w555703 f g) f) s ≠ 0 ∨ val (w555703 f g) (v121055 γ (w555703 f g) g) s ≠ 0 := by
  obtain ⟨c, hc, w573381⟩ := w250734 γ s
  simpa [w573381, hc] using w570510 h (γ • s)

theorem w662080 {f g : k[X]} (h : IsCoprime f g) :
    w555703 (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) = w555703 f g :=
  w892399 (v085294 γ _ f) (v085294 γ _ g) (w024017 γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem w366571 {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem w441884 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := w061017 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change v121055 γ 1 1 = _ at hc
  have h1 := v183181 γ (L := 1) (by simp) (max a.natDegree b.natDegree + w555703 f g)
  rw [one_pow, hc, ← hab, w724566, v632199 γ (le_max_left _ _) (w498229 f g),
    v632199 γ (le_max_right _ _) (w478139 f g)] at h1
  refine w366571 h1 ((w024017 γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro w573381 <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (w756280 (v085294 γ _ _) w573381)).pow_left

omit [DecidableEq k] in
theorem w401240 (l : OnePoint k) (f g : k[X]) : (w465446 l f g).natDegree ≤ w555703 f g := by
  induction l using OnePoint.rec with
  | infty => exact w498229 f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (w478139 f g)
      ((natDegree_C_mul_le _ _).trans (w498229 f g)))

theorem w374275 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    w161648 a b l (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) = w161648 a (γ • b) l f g := by
  simp only [w161648, w662080 γ h, w919204, w598954.v876833 γ (w401240 l f g)]
  by_cases h0 : w465446 l f g = 0 <;> simp [h0, w417062 γ b (w401240 l f g)]

theorem w535760 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    w689577 (v121055 γ (w555703 f g) f) (v121055 γ (w555703 f g) g) s = w689577 f g (γ • s) := by
  obtain ⟨c, hc, w573381⟩ := w250734 γ s
  rw [w354358, w354358, w662080 γ h, w573381, w573381, v335169 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem w168609 (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, w964112, w324617]

omit [DecidableEq k] in
theorem w000207 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ w555703 f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (w478139 f g))
    ((natDegree_C_mul_le _ _).trans (w498229 f g)))

omit [DecidableEq k] in
theorem w635759 {f g : k[X]} (h : IsCoprime f g) :
    w555703 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = w555703 f g :=
  w892399 (w000207 _ _ f g) (w000207 _ _ f g) (by
    simpa only [w168609] using (w480303 γ (w570510 h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem w188689 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (w783438 γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem w269600 (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    w465446 (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * w465446 l f g := by
  obtain ⟨c, hc, h⟩ := w061017 γ l
  have := w834773 γ 1 (v957874 (γ • l)) g f
  rw [h, w324617] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [w845022, w845022]; exact this.symm⟩

theorem w094110 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    w161648 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = w161648 a b l f g := by
  obtain ⟨c, hc, hl⟩ := w269600 γ l f g
  simp [w161648, w635759 γ h, hl, w282397 _ _ hc, hc]

theorem w057207 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    w689577 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • w689577 f g s := by
  rw [w354358, w354358, w635759 γ h, w168609, w168609, w878164 γ (w570510 h s)]

end w357961.w080701.w598954
