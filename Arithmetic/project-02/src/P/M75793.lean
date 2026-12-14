import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w716735

theorem w413921 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, w752861]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def v671116 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (w109557 : Derivation F L M) : Derivation ℤ L M where
  toFun := w109557
  map_add' := w109557.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (w109557 x)
    exact (map_zsmul w109557 n x).trans h1.symm
  map_one_eq_zero' := w109557.map_one_eq_zero
  leibniz' := w109557.leibniz

theorem w064268 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (w109557 : Derivation F L M) (f : L) :
    v671116 w109557 f = w109557 f := rfl

theorem w375820 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    w439130.w705092.v973109 A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [w439130.w705092.v973109, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem w145708 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end w716735

theorem w040175 : w910903 := by
  intro w166456 w397363 w715738 gen red w918528 w258717 w882408 sum F _ _ e R G N a b p hN hR w815993 hb hab hp w463900
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, w635002⟩ := w397363 F G'
  have w926297 : v407544 (e + 1) G' := w815993 F (by exact_mod_cast hN)
  have hgen : w782387 F K (e + 1) := gen F K (e + 1) G' x y w926297 w635002
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := w715738 F K G' x y w926297.1 w926297.2.1 (by rw [w926297.2.2.1]; omega) w635002 a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, w418967⟩ := w166456.w776098 F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨w801563 j, hpc,
    fun w w627839 hws => w418967 w hws (red F K (e + 1) G N x y w w815993 w627839 w635002), fun h hle => ?_⟩
  rw [w716735.w375820] at hle
  have w660186 : ∀ f : K, j f ∈ Subfield.closure (w801563 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (w166456.w658876 F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ w801563 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ w801563 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have w005232 : Subfield.closure {j x, j y} ≤ Subfield.closure (w801563 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [w660186 x, w660186 y]
  obtain ⟨w109557, hD0⟩ := w918528 F
  have w252782 : w716735.v671116 w109557 (j x) = 1 := by
    rw [w716735.w064268, hD0, hj.1, w716735.w413921]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have w594193 : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, w635002.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have w413839 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      w183589 1 (w801563 j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => w258717 F K (e + 1) G' q x y a b j w926297 w635002 hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let w786220 : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (w786220 v) / y)
  have w877104 : ∀ v, (w786220 v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [w786220]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have w965683 : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(w413839 _ (w877104 v)).2]
    simp only [w786220]
    split_ifs <;> simp
  have hη : ∀ v, w183589 1 (w801563 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → w681354 1 (w801563 j) (η v) σ := by
    intro v
    obtain ⟨w795580, w713276, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := w413839 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero w713276 hb, fun σ hσ => ?_⟩
    apply w882408 F K (e + 1) G' (p v) x y a b j w926297 w635002 hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, w183589 1 (w801563 j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      w947869 1 (w801563 j) (θ v) v.1 := by
    intro v
    refine ⟨(w413839 _ (w877104 v)).1, ?_, fun O hO => ?_⟩
    · rw [w965683]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with w573381
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact w573381 (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨w239942, w667311⟩ := w463900 F⸨X⸩ (w716735.v671116 w109557) O (j x) (j y) hY w594193
      simp only [pow_one]
      by_cases w573381 : v a < 1
      · obtain ⟨u, hu, w107972⟩ := w667311 (w716735.w145708 v.1 O hO a w573381)
        refine ⟨u, w005232 hu, ?_⟩
        rw [w252782, mul_one, w716735.w064268, hD0] at w107972
        convert w107972 using 2
        simp [θ, w786220, w573381]
      · obtain ⟨u, hu, w107972⟩ := w239942
        refine ⟨u, w005232 hu, ?_⟩
        rw [w252782, mul_one, w716735.w064268, hD0] at w107972
        convert w107972 using 2
        simp [θ, w786220, w573381]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR w965683
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(w413839 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end w439130.w705092.w113691
