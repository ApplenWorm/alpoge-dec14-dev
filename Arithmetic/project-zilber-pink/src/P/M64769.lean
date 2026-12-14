import P.M15203
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w581521.w527224.w408519
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

section
variable (R : Subring C)
omit [IsUltrametricDist C] in
theorem v418731 [CharZero C] (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (w269440 : ∀ a ∈ R, ‖a‖ < 1 → a / p ∈ R) {x : C}
    (al : IsAlgebraic R x) : ∃ f : Polynomial C, (∀ i, f.coeff i ∈ R) ∧ (∃ j, ‖f.coeff j‖ = 1) ∧ f.eval x = 0 := by
  obtain ⟨g, w586492, hg⟩ := al
  have p0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_contra! c
  have key : ∀ (n : ℕ) i, (g.coeff i : C) / p ^ n ∈ R := fun n => by
    induction n with
    | zero => exact fun i => by simp
    | succ n ih =>
      intro i
      rw [pow_succ, ← div_div]
      refine w269440 _ (ih i) ((hR _ (ih i)).lt_of_ne fun e => c (g.map R.subtype * Polynomial.C ((p : C) ^ n)⁻¹)
        (fun k => by simpa [div_eq_mul_inv] using ih k) ⟨i, by simpa [div_eq_mul_inv] using e⟩ ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_map]
      exact mul_eq_zero_of_left hg _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (show (g.leadingCoeff : C) ≠ 0 from fun z =>
    w586492 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext z)))) lt
  have := hR _ (key n g.natDegree)
  rw [norm_div, norm_pow, div_le_one (pow_pos p0 n)] at this
  exact hn.not_ge this
theorem v807956 (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (L : Subfield C) (le : ∀ a ∈ R, a ∈ L) {y : C} (hy : y ∈ L) (w223984 : ‖y‖ ≤ 1) {f : Polynomial C}
    (f1 : ∀ i, f.coeff i ∈ R) (f2 : ∃ j, ‖f.coeff j‖ = 1) (w207706 : f.eval y = 0) :
    ∃ z ∈ L, ‖z‖ = 1 ∧ IsIntegral R z ∧ IsIntegral R (z * y) := by
  classical
  have it : ∀ w : C, (∀ V : ValuationSubring C, (∀ a ∈ R, a ∈ V) → w ∈ V) → IsIntegral R w := fun w h => by
    have : w ∈ (integralClosure (Subring.closure (R : Set C)) C).toSubring := by
      rw [← iInf_valuationSubring_superset]
      exact Subring.mem_iInf.2 fun V => h V.1 V.2
    rwa [Subring.closure_eq] at this
  obtain ⟨j, hj, w382937⟩ := (f.support.finite_toSet.subset (s := f.support) (t := {j | ‖f.coeff j‖ = 1}) fun j h =>
    Polynomial.mem_support_iff.2 (norm_pos_iff.1 (one_pos.trans_eq (Eq.symm h)))).exists_maximal f2
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff (j + i) * y ^ i := ⟨_, rfl⟩
  have e : ∑ i ∈ Finset.range j, f.coeff i * y ^ i + z * y ^ j = 0 := by
    rw [← w207706, Polynomial.eval_eq_sum_range' (n := j + (f.natDegree + 1)) (by omega), Finset.sum_range_add, hz, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have v : ∀ V : ValuationSubring C, (∀ a ∈ R, a ∈ V) → z ∈ V ∧ z * y ∈ V := fun V h => by
    by_cases c : y ∈ V
    · have : z ∈ V := hz ▸ sum_mem fun i _ => mul_mem (h _ (f1 _)) (pow_mem c i)
      exact ⟨this, mul_mem this c⟩
    have w253539 : y ≠ 0 := fun z => c (z ▸ V.zero_mem)
    have c' := (V.mem_or_inv_mem y).resolve_left c
    have : z * y ∈ V := by
      rw [show z * y = -∑ i ∈ Finset.range j, f.coeff i * y⁻¹ ^ (j - (i + 1)) from mul_right_cancel₀ (pow_ne_zero j w253539) (by
        rw [mul_right_comm, eq_neg_of_add_eq_zero_right e, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
        rw [Nat.add_sub_cancel_left, pow_add, pow_succ, inv_pow]
        field_simp)]
      exact neg_mem (sum_mem fun i _ => mul_mem (h _ (f1 _)) (pow_mem c' _))
    exact ⟨mul_inv_cancel_right₀ w253539 z ▸ mul_mem this c', this⟩
  refine ⟨z, hz ▸ sum_mem fun i _ => mul_mem (le _ (f1 _)) (pow_mem hy i), ?_, it _ fun V h => (v V h).1, it _ fun V h => (v V h).2⟩
  rw [hz, Finset.sum_range_succ', add_comm, pow_zero, mul_one, add_zero, v202846, hj]
  obtain ⟨i, -, hi⟩ := exists_norm_finsetSum_le (Finset.range f.natDegree) fun i => f.coeff (j + (i + 1)) * y ^ (i + 1)
  exact (hi.trans (v904578 le_rfl (v049081 w223984 _))).trans_lt (((hR _ (f1 _)).lt_of_ne fun e => by
    have := w382937 e (by omega); omega).trans_eq hj.symm)
end
theorem w940373 (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (S : Set C) (hS : ∀ a ∈ S, ‖a‖ ≤ 1 ∧ ∃ y ∈ Subring.closure S, ‖a - y ^ p‖ < 1)
    {x : C} (hx : x ∈ Subfield.closure S) (x1 : ‖x‖ ≤ 1) {f : Polynomial C} (f1 : ∀ i, f.coeff i ∈ S) (f2 : ∃ j, ‖f.coeff j‖ = 1)
    (w207706 : f.eval x = 0) : ∃ u ∈ Subfield.closure S, ‖x - u ^ p‖ < 1 := by
  haveI := Fact.mk hp
  let I : Ideal (v129527 C) := ⟨⟨⟨{y | ‖(y : C)‖ < 1}, fun a b => (norm_add_le_max _ _).trans_lt (max_lt a b)⟩,
    norm_zero.trans_lt one_pos⟩, fun c y h => (norm_mul (c : C) y).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c.2
      (norm_nonneg _) h)⟩
  have w136914 : ∀ y : v129527 C, ¬ ‖(y : C)‖ < 1 → ∃ z : v129527 C, (z : C) = (y : C)⁻¹ ∧ z * y = 1 := fun y h =>
    ⟨⟨(y : C)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ (not_lt.1 h))⟩, rfl,
      Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans_le (not_lt.1 h))))⟩
  obtain ⟨k, _, φ, hφ⟩ : ∃ (k : Type) (_ : Field k) (φ : v129527 C →+* k), ∀ y, φ y = 0 ↔ ‖(y : C)‖ < 1 :=
    haveI : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨norm_one.not_lt, fun J y _ h m => (w136914 y h).elim fun z e => e.2 ▸ J.mul_mem_left _ m⟩
    ⟨_, Ideal.Quotient.field I, Ideal.Quotient.mk I, fun y => Ideal.Quotient.eq_zero_iff_mem⟩
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast φ p).symm.trans ((hφ _).2 lt))
  let r : Subfield k := { ((Subfield.closure S).toSubring.comap (v129527 C).subtype).map φ with
    inv_mem' := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases c : φ y = 0
      · exact ⟨y, hy, by rw [c, inv_zero]⟩
      obtain ⟨z, w617143, w020316⟩ := w136914 y (mt (hφ y).2 c)
      exact ⟨z, show (z : C) ∈ Subfield.closure S from w617143 ▸ inv_mem hy, eq_inv_of_mul_eq_one_left (by rw [← map_mul, w020316, map_one])⟩ }
  let k₀ := Subfield.closure (φ '' {y | (y : C) ∈ S})
  have m : Subring.closure S ≤ (k₀.toSubring.comap φ).map (v129527 C).subtype := Subring.closure_le.2 fun a ha =>
    ⟨⟨a, (hS a ha).1⟩, Subfield.subset_closure ⟨_, ha, rfl⟩, rfl⟩
  haveI : PerfectRing k₀ p := .ofSurjective _ p fun a => by
    obtain ⟨c, c1, c2⟩ := (Subfield.closure_le (t := k₀.map (frobenius k p))).2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, w617143, w020316⟩ := (hS _ hy).2
      obtain ⟨z, w209388, rfl⟩ := m w617143
      exact ⟨_, w209388, (map_pow φ z p).symm.trans (sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((hφ (y - z ^ p)).2 w020316))).symm⟩) a.2
    exact ⟨⟨c, c1⟩, Subtype.ext c2⟩
  haveI := PerfectRing.toPerfectField k₀ p
  have alg : IsAlgebraic k₀ (φ ⟨x, x1⟩) := by
    obtain ⟨j, hj⟩ := f2
    refine ⟨∑ i ∈ f.support, Polynomial.monomial i ⟨φ ⟨_, (hS _ (f1 i)).1⟩, Subfield.subset_closure ⟨_, f1 i, rfl⟩⟩, fun z => ?_, ?_⟩
    · have := congrArg (fun g => g.coeff j) z
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Polynomial.mem_support_iff.2 (norm_pos_iff.1 (one_pos.trans_eq hj.symm)), if_true] at this
      exact hj.not_lt ((hφ _).1 (congrArg Subtype.val this))
    · have e : ∑ i ∈ f.support, (⟨_, (hS _ (f1 i)).1⟩ : v129527 C) * (⟨x, x1⟩ : v129527 C) ^ i = 0 := Subtype.ext (by
        push_cast
        exact Polynomial.eval_eq_sum.symm.trans w207706)
      replace e := congrArg φ e
      simp only [map_sum, map_mul, map_pow, map_zero, Polynomial.aeval_monomial] at e ⊢
      exact e
  haveI := isAlgebraic_adjoin_simple alg.isIntegral
  haveI := Algebra.IsAlgebraic.perfectField k₀ (L := k₀⟮φ ⟨x, x1⟩⟯)
  obtain ⟨u, hu⟩ := surjective_frobenius k₀⟮φ ⟨x, x1⟩⟯ p ⟨_, mem_adjoin_simple_self _ _⟩
  obtain ⟨y, w223984, y2⟩ := (adjoin_simple_le_iff (K := r.toIntermediateField fun a : k₀ => (Subfield.closure_le (t := r)).2 (by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y, Subfield.subset_closure hy, rfl⟩) a.2)).2 ⟨⟨x, x1⟩, hx, rfl⟩ u.2
  exact ⟨y, w223984, (hφ (⟨x, x1⟩ - y ^ p)).1 (by rw [map_sub, map_pow, y2, sub_eq_zero]; exact (congrArg Subtype.val hu).symm)⟩
omit [IsUltrametricDist C] in
open UniformSpace in
theorem w458605 {L : Type} [NormedField L] [CompleteSpace C] [IsAlgClosed C] (i : L →+* C) (hi : ∀ a, ‖i a‖ = ‖a‖) (h : L ≃+* L)
    (iso : ∀ a, ‖h a‖ = ‖a‖) : ∃ σ : C ≃+* C, (∀ a, σ (i a) = i (h a)) ∧ ∀ x ∈ closure (Set.range i), ‖σ x‖ = ‖x‖ := by
  have w674330 := AddMonoidHomClass.isometry_of_norm i hi
  have h1 := AddMonoidHomClass.isometry_of_norm h iso
  have h2 := AddMonoidHomClass.isometry_of_norm h.symm fun a => by rw [← iso, h.apply_symm_apply]
  let j := Completion.extensionHom i w674330.continuous
  have w630743 : Isometry j := w674330.completion_extension
  have w367541 : ∀ a : L, j a = i a := Completion.extensionHom_coe i w674330.continuous
  let g := Completion.mapRingEquiv h h1.continuous h2.continuous
  have g1 : Isometry g := h1.completion_map
  letI := j.toAlgebra
  obtain ⟨σ, hσ⟩ := w005141 (Ω := C) g
  replace hσ : ∀ a, σ (j a) = j (g a) := hσ
  refine ⟨σ, fun a => by rw [← w367541, hσ, ← w367541]; exact congrArg j (Completion.map_coe h1.uniformContinuous a), fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := closure_minimal (t := Set.range j) (Set.range_subset_iff.2 fun a : L => ⟨(a : Completion L), w367541 a⟩) w630743.isClosedEmbedding.isClosed_range hx
  rw [hσ, w630743.norm_map_of_map_zero (map_zero j), w630743.norm_map_of_map_zero (map_zero j), g1.norm_map_of_map_zero (map_zero g)]

end
end w581521.w527224.w408519
