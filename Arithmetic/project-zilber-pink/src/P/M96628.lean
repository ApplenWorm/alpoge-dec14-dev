import P.M10039
import P.M40684
import P.M00157

set_option autoImplicit false

namespace w581521.v974137.T
open MvPolynomial

theorem w086442 {F L : Type*} [Field F] [Field L] [Algebra F L] (R' : Subring F) {P : Polynomial F} (hP : P.Monic) {b : L}
    (h0 : Polynomial.aeval b P = 0) (c : F) (h : ∀ i < P.natDegree, P.coeff i * c ^ (P.natDegree - i) ∈ R') :
    IsIntegral R' (c • b) := by
  obtain ⟨Q, e, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap R' F) (p := P.scaleRoots c)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i => by
      rw [Polynomial.coeff_scaleRoots]
      rcases lt_trichotomy i P.natDegree with l | rfl | l
      · exact ⟨⟨_, h i l⟩, rfl⟩
      · exact ⟨1, by simp [hP.coeff_natDegree]⟩
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt l]⟩) ((Polynomial.monic_scaleRoots_iff c).mpr hP)
  refine ⟨Q, hQ, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, e, Algebra.smul_def]
  exact Polynomial.scaleRoots_aeval_eq_zero h0

theorem w023801 {F L : Type*} [Field F] [Field L] [Algebra F L] {R R' : Subring F} {s : F} (hs : s ∈ R')
    (h : ∀ a ∈ R, ∃ j : ℕ, s ^ j * a ∈ R') {b : L} (hb : IsIntegral R b) : ∃ j : ℕ, IsIntegral R' (s ^ j • b) := by
  obtain ⟨P, hP, h0⟩ := hb
  choose j hj using fun i => h _ (P.coeff i).2
  refine ⟨∑ i ∈ Finset.range P.natDegree, j i, w086442 R' (hP.map (algebraMap R F))
    ((Polynomial.aeval_map_algebraMap F b P).trans h0) _ fun i hi => ?_⟩
  rw [hP.natDegree_map] at hi ⊢
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' ((Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi)))
  rw [← pow_mul, hd, pow_add, Polynomial.coeff_map, mul_comm, mul_assoc]
  exact mul_mem (pow_mem hs d) (hj i)

variable {k σ : Type*} [Field k] (V : ValuationSubring k) (F : Type*) [Field F] [Algebra (MvPolynomial σ k) F]
  [IsFractionRing (MvPolynomial σ k) F] [Algebra k F] [IsScalarTower k (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F
noncomputable def w589918 (i : σ) : Subring F := (w290733 σ V F).toSubring ⊓
  ((w207025 k σ).extendToLocalization (w790290 k σ) F).valuationSubring.toSubring ⊓
    Subring.closure (insert (ι (X i))⁻¹ (Set.range ι))
variable {V F}

theorem w701571 {i : σ} {f : F} : f ∈ w589918 V F i ↔ ∃ (N : ℕ) (q : MvPolynomial σ k), w076845 V q ∧ q.totalDegree ≤ N ∧
    f = ι q / ι (X i ^ N) := by
  have x0 : ∀ N : ℕ, ι (X i ^ N) ≠ 0 := fun N => by simp
  have pr : ∀ N : ℕ, v785893 V (X i ^ N : MvPolynomial σ k) := fun N => X_pow_eq_monomial (R := k) ▸ w052512 _
  have dg : ∀ (N : ℕ) q, (w207025 k σ).extendToLocalization (w790290 k σ) F (ι q / ι (X i ^ N)) ≤ 1 ↔ q.totalDegree ≤ N := fun N q => by
    by_cases h : q = 0
    · simp [h]
    rw [map_div₀, Valuation.extendToLocalization_apply_map_apply, Valuation.extendToLocalization_apply_map_apply, w773981 h,
      w773981 (pr N).v164908, totalDegree_X_pow, div_le_one (by positivity), pow_le_pow_iff_right₀ one_lt_two]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨N, q, e⟩ : ∃ (N : ℕ) (q : MvPolynomial σ k), f * ι (X i ^ N) = ι q := by
      clear h1 h2
      induction h3 using Subring.closure_induction with
      | mem x hx =>
        obtain rfl | ⟨q, rfl⟩ := hx
        exacts [⟨1, 1, by simp⟩, ⟨0, q, by simp⟩]
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨0, 1, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨N, q, e⟩ := hx
        obtain ⟨N', q', e'⟩ := hy
        exact ⟨N + N', q * X i ^ N' + q' * X i ^ N, by rw [map_add, map_mul, map_mul, ← e, ← e', pow_add, map_mul]; ring⟩
      | neg x _ hx => exact hx.imp fun N ⟨q, e⟩ => ⟨-q, by rw [map_neg, ← e, neg_mul]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨N, q, e⟩ := hx
        obtain ⟨N', q', e'⟩ := hy
        exact ⟨N + N', q * q', by rw [map_mul, ← e, ← e', pow_add, map_mul]; ring⟩
    have e' := eq_div_of_mul_eq (x0 N) e
    exact ⟨N, q, w220690.mp (e ▸ mul_mem h1 (w220690.mpr (pr N).1)), (dg N q).mp (e' ▸ h2), e'⟩
  · rintro ⟨N, q, h1, h2, rfl⟩
    refine ⟨⟨w764372 h1 (pr N), (dg N q).mpr h2⟩, ?_⟩
    rw [div_eq_mul_inv, map_pow, ← inv_pow]
    exact mul_mem (Subring.subset_closure (.inr ⟨q, rfl⟩)) (pow_mem (Subring.subset_closure (.inl rfl)) N)

theorem w401573 (i : σ) : IsIntegrallyClosedIn (w589918 V F i) F := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun f hf => ⟨⟨w090660 hf _ fun a => a.2.1.1, w090660 hf _ fun a => a.2.1.2⟩, ?_⟩
  obtain ⟨j, P, hP, h0⟩ := w023801 (R' := (ι).range) (s := ι (X i)) ⟨_, rfl⟩ (fun a ha => by
    obtain ⟨N, q, -, -, rfl⟩ := w701571.mp ha
    exact ⟨N, q, by rw [map_pow, mul_div_cancel₀ _ (by simp)]⟩) hf
  obtain ⟨Q, rfl, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective _ (ι).rangeRestrict_surjective P) hP
  obtain ⟨q, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := MvPolynomial σ k) (K := F)
    ⟨Q, hQ, by rwa [Polynomial.eval₂_map] at h0⟩
  rw [← inv_smul_smul₀ (pow_ne_zero j (by simp : ι (X i) ≠ 0)) f, ← e, ← inv_pow]
  exact mul_mem (pow_mem (Subring.subset_closure (.inl rfl)) j) (Subring.subset_closure (.inr ⟨q, rfl⟩))

theorem w869860 (i : σ) : IsFractionRing (w589918 V F i) F := by
  refine .of_field _ _ fun f => ?_
  obtain ⟨c, c0, a, b, ha, hb, e⟩ := w526298 (σ := σ) (V := V) f
  obtain ⟨d, w285140, d0, hd⟩ := v927822 V V.toSubring (fun _ h => h) (fun _ : Unit => c) fun _ => ⟨c⁻¹, inv_ne_zero c0, by simp [c0]⟩
  refine ⟨⟨_, w701571.mpr ⟨a.totalDegree + b.totalDegree, d • a, ha.smul w285140, (totalDegree_smul_le ..).trans le_self_add, rfl⟩⟩,
    ⟨_, w701571.mpr ⟨a.totalDegree + b.totalDegree, (d * c) • b, hb.1.smul (hd ()), (totalDegree_smul_le ..).trans le_add_self, rfl⟩⟩, ?_⟩
  show f = _ / _ / (_ / _)
  rw [div_div_div_cancel_right₀ (by simp), w241275, w241275, ← e, eq_div_iff (smul_ne_zero (mul_ne_zero d0 c0) (by simpa using hb.v164908)),
    mul_smul_comm, smul_mul_assoc, mul_smul]

theorem w773363 [Finite σ] {i i' : σ} (ne : i ≠ i') (j : ℕ) : ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ w589918 V F i, ∀ a' ∈ w589918 V F i',
    ∀ o ∈ (w290733 σ V F).toSubring, (ι (X i) / ι (X i')) ^ j * a - a' = η • o →
      ∃ w ∈ W, ∃ o' ∈ (w290733 σ V F).toSubring, a - w = η • o' := by
  classical
  refine ⟨(restrictTotalDegree σ k j).map ((LinearMap.mulRight k (ι (X i ^ j))⁻¹).comp (IsScalarTower.toAlgHom k _ F).toLinearMap),
    (Module.Finite.iff_fg.mp inferInstance).map _, fun η _ a ha a' ha' o ho e => ?_⟩
  obtain ⟨N, q, h1, h2, rfl⟩ := w701571.mp ha
  obtain ⟨N', q', w860464, -, rfl⟩ := w701571.mp ha'
  have pr : ∀ (l : σ) (N : ℕ), v785893 V (X l ^ N : MvPolynomial σ k) := fun l N => X_pow_eq_monomial (R := k) ▸ w052512 _
  have x0 : ∀ l, ι (X l) ≠ 0 := fun l => by simp
  set r := X i' ^ N' * (X i ^ j * q) - X i ^ N * (X i' ^ j * q') with w485201
  have e2 : ι r = η • (o * ι (X i ^ N * X i' ^ (j + N'))) := by
    rw [← smul_mul_assoc, ← e, w485201]
    simp only [map_sub, map_mul, map_pow]
    have := x0 i
    have := x0 i'
    rw [div_pow, pow_add]
    field_simp
  obtain ⟨r', hr', w694113⟩ : ∃ r', w076845 V r' ∧ r = η • r' := by
    by_cases w512593 : η = 0
    · exact ⟨0, fun _ => zero_mem _, IsFractionRing.injective _ F (by simp [e2, w512593])⟩
    · refine ⟨η⁻¹ • r, w220690 (F := F).mp ?_, (smul_inv_smul₀ w512593 r).symm⟩
      rw [w241275, e2, inv_smul_smul₀ w512593]
      exact mul_mem ho (w220690.mpr ((pr i N).mul (pr i' _)).1)
  set u := X i ^ j * q with w012213
  have w293545 := u.divMonomial_add_modMonomial (Finsupp.single i N)
  have w457948 : u.modMonomial (Finsupp.single i N) = η • (r'.divMonomial (Finsupp.single i' N')).modMonomial (Finsupp.single i N) := by
    ext d
    by_cases h : Finsupp.single i N ≤ d
    · simp [coeff_modMonomial_of_le _ h]
    rw [coeff_smul, coeff_modMonomial_of_not_le _ h, coeff_modMonomial_of_not_le _ h, coeff_divMonomial, ← coeff_smul, ← w694113, w485201,
      coeff_sub, X_pow_eq_monomial, coeff_monomial_mul, one_mul, X_pow_eq_monomial (n := i), coeff_monomial_mul', if_neg, sub_zero]
    simpa [Finsupp.single_le_iff, ne] using h
  refine ⟨_, ⟨u.divMonomial (Finsupp.single i N), (mem_restrictTotalDegree ..).mpr (Finset.sup_le fun d hd => ?_), rfl⟩, _,
    w764372 (a := (r'.divMonomial (Finsupp.single i' N')).modMonomial (Finsupp.single i N)) (fun d => ?_) (pr i (N + j)), ?_⟩
  · have := (le_totalDegree (p := u) (s := Finsupp.single i N + d) (mem_support_iff.mpr (by
      rw [← coeff_divMonomial]; exact mem_support_iff.mp hd))).trans
      (totalDegree_mul _ _)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, totalDegree_X_pow] at this
    omega
  · by_cases h : Finsupp.single i N ≤ d
    · simp [coeff_modMonomial_of_le _ h]
    · rw [coeff_modMonomial_of_not_le _ h, coeff_divMonomial]; exact hr' _
  · rw [← smul_div_assoc, ← w241275, ← w457948, eq_sub_of_add_eq' w293545, ← X_pow_eq_monomial]
    show _ - ι _ * _ = _
    generalize u.divMonomial _ = y
    simp only [w012213, map_sub, map_mul, map_pow]
    field_simp [x0 i]
    ring

theorem v748064 [Finite σ] [IsAlgClosed k] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra k L] [IsScalarTower k F L] {i i' : σ} (ne : i ≠ i') {π : k} (w837908 : π ≠ 0) (w988225 : π ∈ V)
    (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε) {e e' : L} (he : IsIntegral (w589918 V F i) e)
    (w681963 : IsIntegral (w589918 V F i') e') (h : IsIntegral (w290733 σ V F).toSubring (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral (w290733 σ V F).toSubring (π⁻¹ • (e - e'))) :
    IsIntegral (w290733 σ V F).toSubring (π⁻¹ • e) ∨ IsIntegral (w290733 σ V F).toSubring (π⁻¹ • (e - 1)) := by
  have := w401573 (V := V) (F := F) (σ := σ)
  have := w869860 (V := V) (F := F) i
  have : IsIntegrallyClosedIn (w290733 σ V F).toSubring F :=
    Subring.isIntegrallyClosedIn_iff.mpr fun f hf => w090660 hf _ fun a => a.2
  refine w978752 V _ (w589918 V F i) (w589918 V F i') (fun _ h => h.1.1) (fun _ h => h.1.1) (fun c hc => ?_) w526298 w603871 (fun b hb => ?_) w837908 w988225 arch he w681963 h h'
  · rw [Algebra.algebraMap_eq_smul_one, ← map_one ι, ← w241275]; exact w220690.mpr ((w052512 0).1.smul hc)
  obtain ⟨j, hj⟩ := w023801 (R' := w589918 V F i') (s := ι (X i) / ι (X i'))
    (w701571.mpr ⟨1, X i, (w052512 _).1, (totalDegree_X i).le, by rw [pow_one]⟩) (fun a ha => by
      obtain ⟨N, q, h1, h2, rfl⟩ := w701571.mp ha
      exact ⟨N, w701571.mpr ⟨N, q, h1, h2, by
        rw [div_pow, map_pow, map_pow, div_mul_div_comm, mul_comm (ι (X i') ^ N), mul_div_mul_left _ _ (by simp)]⟩⟩) hb
  exact ⟨_, hj, w773363 ne j⟩

end w581521.v974137.T
