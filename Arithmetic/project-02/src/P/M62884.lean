import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace v818345

def w273081 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem w316648 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    w273081 m hm v = v ᵥ* m := rfl

theorem w646720 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (w273081 m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem w202559 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (w702225 Ω F ρ)) :
    w592866 (d.image (w702225.v157470 m)) = w592866 d := by
  funext V; simp [w592866, Finset.sup_image, Function.comp_def, w702225.v157470]

theorem w882861 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (w702225 Ω F ρ)) :
    v458770 (d.image (w702225.v157470 m)) = v458770 d := by
  funext V; simp [v458770, Finset.sup_image, Function.comp_def, w702225.v157470]

theorem w322981 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (w702225 Ω F ρ)) :
    w410163 (d.image (w702225.v157470 m)) = (w410163 d).image (· ᵥ* m) := by
  simp [w410163, Finset.image_image, Function.comp_def, w702225.v157470]

theorem w718541 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (w702225 Ω F ρ)) :
    w648733 (d.image (w702225.v157470 m)) = (w648733 d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [w648733, Finset.image_image, Function.comp_def, w702225.v157470]

theorem w778462 (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (w702225 Ω F ρ)) : v142819 b (d.image (w702225.v157470 m)) = (· ᵥ* m) '' v142819 b d := by
  have hs : Submodule.span b.integer (w410163 (d.image (w702225.v157470 m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (w410163 d : Set (Fin ρ → Ω))).map
        (((w273081 m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, w322981, Finset.coe_image]; rfl
  ext v
  simp only [v142819, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [w702225.v157470, LinearEquiv.restrictScalars_symm_apply, w646720, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [w702225.v157470, w646720, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem w802103 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.v157470 m).v674267 V ᵥ* m.map (algebraMap Ω F) = E.v674267 V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.v157470 m).v674267 V = 0 := funext fun j => by simp [Ext.v674267, Ext.v157470, hx]
    have h2 : E.v674267 V = 0 := funext fun j => by simp [Ext.v674267, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.v157470 m).v674267 V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.v674267, Ext.v157470, hx]
    have h2 : E.v674267 V = E.h := funext fun j => by simp [Ext.v674267, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem w737027 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (w702225 Ω F ρ)) (h : w668408 (E.v157470 m) n d) : w668408 E n (d.image (w702225.v157470 m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, w477261⟩, w114966⟩ := h
  refine ⟨⟨⟨w702225.v157470 m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (w410163 d : Set (Fin ρ → Ω))) =
        ((w273081 m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (w410163 d : Set (Fin ρ → Ω))) := rfl
    rw [w322981, Finset.coe_image, e, Submodule.span_image, w477261, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := w114966 V hV
  refine ⟨by rw [w202559]; exact h1, by rw [w882861]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [w202559]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.v157470 m).v674267 V k) ≤ w592866 d V := h3 i hi
  have key : (w702225.v157470 m i).g.1 j - (w702225.v157470 m i).g.2 * E.v674267 V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.v157470 m).v674267 V k) * algebraMap Ω F (m k j) := by
    rw [← w802103 E m hm V]
    simp only [w702225.v157470, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ w592866 d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = w592866 d V := mul_one _

theorem w638071 (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : w467740 F ρ) :
    w687699 κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = w687699 (m *ᵥ κ) g := by
  simp only [w687699, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem w703007 (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (w467740 F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : v088177 E P G V u x σ) :
    v088177 ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : w467740 F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : w467740 F ρ →ₗ[F] w467740 F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : w467740 F ρ →ₗ[V] w467740 F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have w000959 : ∀ (u : F) (g : w467740 F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have w974735 : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : w467740 F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, w000959, w974735, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [w000959, w974735]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem w443677 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (w702225 Ω F ρ)) (V : ValuationSubring F) (h : w514595 t (E.v157470 m) b d V) :
    w514595 t E b (d.image (w702225.v157470 m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, w905690, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [w202559]; exact w905690, hxV, ?_, heq⟩
  rw [w778462 b m hm, w322981, w718541]
  simp only [Finset.coe_image]
  exact w703007 m _ _ _ V u x σ hS

theorem w104482 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (w702225 Ω F ρ))
    (V : ValuationSubring F) (h : w411677 (E.v157470 m) d V) : w411677 E (d.image (w702225.v157470 m)) V := by
  rw [w411677, Finset.forall_mem_image]
  intro i hi
  have e : w687699 E.κ (w702225.v157470 m i).g = w687699 (E.v157470 m).κ i.g := w638071 E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨w702225.v157470 m i', Finset.mem_image_of_mem _ hi', w702225.v157470 m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem w340553 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (w702225 Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ v142819 b d, b ((E.v157470 m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ v142819 b (d.image (w702225.v157470 m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [w778462 b m hm]
  rintro _ ⟨v, w573381, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.v157470 m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v w573381

theorem w818008 (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem w309752 (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    w553964 (b (x * c)) = w553964 (b x) + w553964 (b c) := by
  simp only [w553964, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem w120268 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (w702225 Ω F ρ)) (z y : ℝ) (h : w711897 (E.v157470 m) b d z y) :
    w711897 E b (d.image (w702225.v157470 m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := w818008 b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [w778462 b m hm]
    rintro _ ⟨v, w573381, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v w573381)
  · rw [w778462 b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.v157470 m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, w309752 b h3 hm, w309752 b hmm hm]
    linarith

theorem w850326 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (w702225 Ω F ρ)) (μ : w877358 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : v028199 t (E.v157470 m) n b d μ 𝒱 z) : v028199 t E n b (d.image (w702225.v157470 m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold v148612
    rw [w202559, w882861]
    exact h2
  · rw [w882861]
    exact h3
  · rw [w202559]
    exact h4

end v818345

open v818345 in
theorem w409216 : w700207 := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, w365556, w463900, w138262⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨w737027 E m hm n d hadm, fun V hV => w443677 t E m hm b.1 d V (w365556 V hV),
    fun V hV => w104482 E m d V (w463900 V hV), w340553 t E m hm b.1 d w138262⟩,
    z, μ, 𝒱, w120268 E m hm b.1 d z y hP, w850326 t E m n b.1 d μ 𝒱 z hC⟩

end w439130.w893729.v024315
