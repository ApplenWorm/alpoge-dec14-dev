import P.M28939
import P.M31695
import P.M64233
import P.M15912
import P.M95799

set_option autoImplicit false

noncomputable section
namespace w056784.P
open w810138 w228282 Matrix Complex MvPolynomial
open w299695 (w524132 E w731930 Le)
open w228282.w642562 (w870640 ht w022064 w958879 v019152)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def v674267 (x : ℂ) : ℝ := w958879 ![x, 1]
def v593690 {ι : Type} (x : ι → ℂ) (d : ℕ) : Prop := ∃ (k : w870640) (_ : NumberField k), Module.finrank ℚ k ≤ d ∧ ∀ i, x i ∈ k
def w448691 {ι : Type} (x : ι → ℂ) (t : ℝ) : Prop := ∀ i, v674267 (x i) ≤ t

section
variable {ι κ : Type} {x : ι → ℂ} {y : κ → ℂ} {d e : ℕ} {t : ℝ}

theorem v593690.v376620 (h : v593690 x d) (he : d ≤ e) (hy : ∀ k : w870640, (∀ i, x i ∈ k) → ∀ j, y j ∈ k) : v593690 y e :=
  let ⟨k, n, a, b⟩ := h
  ⟨k, n, a.trans he, hy k b⟩

theorem v593690.elim (h : v593690 x d) (h' : v593690 y e) : v593690 (Sum.elim x y) (d * e) := by
  obtain ⟨k, _, a, b⟩ := h
  obtain ⟨k', _, a', b'⟩ := h'
  refine ⟨k ⊔ k', NumberField.of_module_finite ℚ _, (IntermediateField.finrank_sup_le k k').trans
    (Nat.mul_le_mul a a'), ?_⟩
  rintro (i | i)
  exacts [le_sup_left (b := k') (b i), le_sup_right (a := k) (b' i)]

theorem v593690.map (h : v593690 x d) (σ : ℂ ≃+* ℂ) : v593690 (fun i => σ (x i)) d := by
  obtain ⟨k, _, a, b⟩ := h
  let f := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  have := f.toLinearEquiv.finiteDimensional
  exact ⟨k.map (σ : ℂ →+* ℂ).toRatAlgHom, NumberField.of_module_finite ℚ _, f.toLinearEquiv.finrank_eq.symm.trans_le a,
    fun i => ⟨x i, b i, rfl⟩⟩

theorem v593690.v784864 (h : v593690 x d) (i : ι) : x i ∈ F.w340002 :=
  let ⟨k, _, _, b⟩ := h
  w556295.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨x i, b i⟩ : k)).algHom k.val)

variable (h0 : v019152)
include h0
theorem w992191 (k : w870640) [NumberField k] (x : k) : v674267 x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by
      rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1

theorem w085725 (σ : ℂ ≃+* ℂ) (x : ℂ) : v674267 (σ x) = v674267 x := by
  rw [v674267, v674267, ← (h0.1 _ ![x, 1]).2.2.1 σ]
  congr 1
  funext i
  fin_cases i <;> simp

theorem w273801 [Fintype ι] (h : w574571 x d t) : v593690 x d ∧ w448691 x t ∧ 0 ≤ t := by
  obtain ⟨k, _, z, a, b, c⟩ := h
  have n : ∀ i ∈ Finset.univ, 0 ≤ Height.logHeight₁ (z i) := fun _ _ => Height.zero_le_logHeight₁ _
  refine ⟨⟨k, inferInstance, a, fun i => b i ▸ (z i).2⟩, fun i => le_trans ?_ c,
    (div_nonneg (Finset.sum_nonneg n) (Nat.cast_nonneg _)).trans c⟩
  rw [← b, w992191 h0]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum n (Finset.mem_univ i)) (Nat.cast_nonneg _)

theorem w375327 [Fintype ι] (h : v593690 x d) : w574571 x d (∑ i, v674267 (x i)) := by
  obtain ⟨k, _, a, b⟩ := h
  refine ⟨k, inferInstance, fun i => ⟨x i, b i⟩, a, fun _ => rfl, le_of_eq ?_⟩
  rw [ht, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (w992191 h0 k ⟨x i, b i⟩).symm

theorem w786984 [Fintype ι] (h : v593690 x d) (h' : w448691 x t) (t0 : 0 ≤ t) {U : ℕ} (hU : Fintype.card ι ≤ U) : w574571 x d (U * t) := by
  obtain ⟨k, n, z, a, b, c⟩ := w375327 h0 h
  refine ⟨k, n, z, a, b, c.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h' i).trans ?_)⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hU) t0

theorem w764603 (h : v593690 x d) (h' : w448691 x t) : w448691 (w022064 x) (2 * t) := fun i => by
  obtain ⟨k, _, -, b⟩ := h
  have a := Height.logHeight₁_mul_le (⟨_, b i.1⟩ : k) (⟨_, b i.2⟩ : k)⁻¹
  rw [Height.logHeight₁_inv] at a
  have c := div_le_div_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k))
  rw [add_div, ← w992191 h0, ← w992191 h0, ← w992191 h0] at c
  have e : v674267 (x i.1 * (x i.2)⁻¹) ≤ v674267 (x i.1) + v674267 (x i.2) := c
  rw [w022064, div_eq_mul_inv]
  linarith [h' i.1, h' i.2]

theorem v485831 {n : ℕ} (hn : 0 < n) : v593690 (fun _ : Unit => ex (1 / n)) n ∧ v674267 (ex (1 / n)) = 0 := by
  have h : ex (1 / n) ^ n = 1 := by
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [ex, ← exp_nat_mul]
    exact Eq.trans (congrArg exp (by field_simp)) exp_two_pi_mul_I
  generalize ex (1 / n) = z at h
  have r : Polynomial.aeval z (Polynomial.X ^ n - Polynomial.C (1 : ℚ)) = 0 := by simp [h]
  have i : IsIntegral ℚ z := ⟨_, Polynomial.monic_X_pow_sub_C 1 hn.ne', r⟩
  have := IntermediateField.adjoin.finiteDimensional i
  have w086941 : NumberField (IntermediateField.adjoin ℚ {z}) := NumberField.of_module_finite ℚ _
  have m := IntermediateField.mem_adjoin_simple_self ℚ z
  refine ⟨⟨_, w086941, ?_, fun _ => m⟩, ?_⟩
  · rw [IntermediateField.adjoin.finrank i]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) (Polynomial.X_pow_sub_C_ne_zero hn 1)).trans_eq
      Polynomial.natDegree_X_pow_sub_C
  · have a := Height.logHeight₁_pow (⟨z, m⟩ : IntermediateField.adjoin ℚ {z}) n
    rw [show (⟨z, m⟩ : IntermediateField.adjoin ℚ {z}) ^ n = 1 from Subtype.ext (by simpa using h),
      Height.logHeight₁_one] at a
    rw [show v674267 z = _ from w992191 h0 _ ⟨z, m⟩, (mul_eq_zero.1 a.symm).resolve_left (by positivity), zero_div]
end

theorem w175206 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w022064 y = w022064 x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact funext fun _ => mul_div_mul_left _ _ s0

theorem w849590 {A κ : Type} {θ : A → κ → ℂ} {p : A} {c : κ} (h : θ p c ≠ 0) : w478944 (θ p) (F.v343061 θ c p) :=
  ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩

theorem w312548 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) {x y : κ → ℂ} (e : w478944 x y) :
    eval y P = 0 ↔ eval x P = 0 :=
  w858241 (θ := id) (K := Set.univ) ⟨k, P, h, fun _ => trivial, rfl⟩ e

theorem w399633 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := v109832.1 h
  v109832.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem w008112 {σ : Type} {K : Subfield ℂ} (i : σ) {c : ℂ} (h : c ∈ K) : Over K (X i - C c) :=
  v109832.2 ⟨X i - C ⟨c, h⟩, by simp⟩

theorem w817769 {σ : Type} (x : σ → ℂ) (f : MvPolynomial σ ℤ) : eval x (map (Int.castRingHom ℂ) f) = aeval x f := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

section
variable {μ κ : Type}
abbrev wt (μ κ : Type) : μ ⊕ κ → ℕ := Sum.elim (fun _ => 0) fun _ => 1
def w743629 (a : μ → ℂ) : MvPolynomial (μ ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial κ ℂ := bind₁ (Sum.elim (fun i => C (a i)) X)

theorem w769850 (a : μ → ℂ) (y : κ → ℂ) (P : MvPolynomial (μ ⊕ κ) ℂ) : eval y (w743629 a P) = eval (Sum.elim a y) P := by
  rw [w743629, w979088]
  congr 2
  funext i
  rcases i with i | i <;> simp

theorem w289341 (a : μ → ℂ) {P : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (wt μ κ) k) :
    (w743629 a (map (Int.castRingHom ℂ) P)).IsHomogeneous k := by
  rw [P.as_sum, map_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [map_monomial, w743629, bind₁_monomial, ← h (mem_support_iff.1 hm), Finsupp.weight_apply]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  show IsHomogeneous _ (m i * wt μ κ i)
  rw [mul_comm]
  refine IsHomogeneous.pow ?_ _
  rcases i with i | i
  exacts [isHomogeneous_C _ _, isHomogeneous_X _ _]

theorem w269512 (a : μ → ℂ) {P : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (wt μ κ) k) {x y : κ → ℂ}
    (e : w478944 x y) : aeval (Sum.elim a y) P = 0 ↔ aeval (Sum.elim a x) P = 0 := by
  rw [← w817769, ← w817769, ← w769850, ← w769850, w312548 (w289341 a h) e]

variable [Fintype μ] [Fintype κ]
theorem w569586 {P : MvPolynomial (μ ⊕ κ) ℤ} {b : ℕ} {B : ℝ} (h : w250134.w418758 P b B) {m : μ ⊕ κ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    Finsupp.weight (wt μ κ) m ≤ b := by
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hm)).trans (w250134.w172155.v527400 _ P b B h).1)
  rw [Finsupp.weight_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases i with i | i <;> simp

theorem w731071 {A : Type} (X : Set A) (θ : A → κ → ℂ) {R R' : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : w294455 R 𝒢)
    (hR : R ≤ R') {a : μ → ℂ} {K : Subfield ℂ} (ha : ∀ i, a i ∈ K) : w299695.w981314 X θ K R' (v996760 X θ 𝒢 a) := by
  refine ⟨(fun P => w743629 a (map (Int.castRingHom ℂ) P)) '' 𝒢, ?_, by simp only [v996760, Set.forall_mem_image, w769850, w817769]⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨p, k, hk⟩ := h P hP
  refine ⟨?_, w890535 (fun m => by rw [coeff_map]; exact intCast_mem K _) _ ?_⟩
  · by_cases z : P = 0
    · exact ⟨0, Nat.zero_le _, by simp only [z, map_zero]; exact isHomogeneous_zero _ _ _⟩
    · obtain ⟨m, hm⟩ := ne_zero_iff.1 z
      exact ⟨k, ((hk hm).symm.trans_le (w569586 p hm)).trans hR, w289341 a hk⟩
  · rintro (i | i)
    exacts [w172925 (ha i), w701656 K i]

theorem w386859 (p2 : w250134.w260135) {f : MvPolynomial (μ ⊕ κ) ℤ} {b : ℕ} (h : w250134.w418758 f b (2 ^ b)) (c : κ) :
    ∃ P : MvPolynomial (μ ⊕ κ) ℤ, w250134.w418758 P (b + b) (((b + 1) * ((b + 1) ^ Fintype.card (μ ⊕ κ) * 2 ^ b) : ℕ) : ℝ) ∧
      P.IsWeightedHomogeneous (wt μ κ) b ∧
      ∀ (a : μ → ℂ) (y : κ → ℂ), y c = 1 → aeval (Sum.elim a y) P = aeval (Sum.elim a y) f := by
  classical
  obtain ⟨h1, h2⟩ := w250134.w172155.v527400 _ f b _ h
  refine ⟨∑ k ∈ Finset.range (b + 1), X (.inr c) ^ (b - k) * weightedHomogeneousComponent (wt μ κ) k f, ?_,
    IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_, fun a y hy => ?_⟩
  · refine (w250134.w418758.v078602 _ fun k _ => (((w250134.w418758.X _).pow (b - k)).mul (p2 _ _ b (2 ^ b) (le_trans
      (totalDegree_le_of_support_subset fun m hm => ?_) h1) fun m => ?_)).mono (by omega)
      (by rw [one_pow, one_mul])).mono le_rfl (by simp)
    · rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
      exact mem_support_iff.2 fun z => hm (by simp [z])
    · rw [coeff_weightedHomogeneousComponent]
      split_ifs
      exacts [h2 m, by simp]
  · have := ((isWeightedHomogeneous_X ℤ (wt μ κ) (.inr c)).pow (b - k)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := wt μ κ) k f)
    rwa [show wt μ κ (.inr c) = 1 from rfl, smul_eq_mul, mul_one, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · simp only [map_sum, map_mul, map_pow, aeval_X, Sum.elim_inr, hy, one_pow, one_mul]
    rw [← map_sum]
    congr 1
    ext m
    simp only [coeff_sum, coeff_weightedHomogeneousComponent, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with k
    · rfl
    · exact (by_contra fun z => k (Nat.lt_succ_of_le (w569586 h z)) : f.coeff m = 0).symm
end

theorem w095371 {σ : Type} {f : MvPolynomial σ ℤ} {b b' R : ℕ} (h : w250134.w418758 f b (2 ^ b')) (h1 : b ≤ R) (h2 : b' ≤ R) :
    w250134.w418758 f R (2 ^ R) := h.mono h1 (pow_le_pow_right₀ one_le_two h2)

theorem w807417 {σ τ : Type} {f : MvPolynomial σ ℤ} {b : ℕ} {B : ℝ} (h : w250134.w418758 f b B) (k : σ → τ) :
    w250134.w418758 (rename k f) b B := fun t ρ h1 h2 => by
  rw [aeval_rename]
  exact h _ ρ h1 fun i => h2 _

theorem w229669 {σ : Type} (α : σ →₀ ℕ) : w250134.w418758 (monomial α 1) α.degree 1 := fun t ρ _ h2 => by
  rw [aeval_monomial, map_one, one_mul, one_mul, Finsupp.prod, norm_prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h2 i) _)

theorem v952775 {U : ℕ} (hU : w524132 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ 2 * (U * (U * (U * X) ^ U + 1))) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have x1 : 1 ≤ X := by linarith
  have a : (U : ℝ) ≤ X ^ U := (show (U : ℝ) ≤ 2 ^ U by exact_mod_cast Nat.lt_two_pow_self.le).trans
    (pow_le_pow_left₀ zero_le_two hX U)
  have b : 1 ≤ U * (U * X) ^ U := one_le_mul_of_one_le_of_one_le u1 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le u1 x1))
  calc x ≤ 2 * (U * (2 * (U * (U * X) ^ U))) := h.trans (by gcongr; linarith)
    _ ≤ X * (X ^ U * (X * (X ^ U * (X ^ U * X) ^ U))) := by gcongr
    _ = X ^ ((U + 1) * (U + 2)) := by ring
    _ ≤ _ := pow_le_pow_right₀ x1 (w299695.w938564 hU ((Le.mul (Le.add (Le.v570375 le_rfl) Le.v952775)
        (Le.add (Le.v570375 le_rfl) Le.v952775) : Le 2 U _).mono))

end w056784.P
