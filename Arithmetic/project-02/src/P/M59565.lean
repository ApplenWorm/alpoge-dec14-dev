import P.M17359
import P.M99899
import P.M85553
import P.M43972

namespace w439130.w902588.w647378

namespace w287671

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem w613077 (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ w083519 Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem w335839 (φ : F →+* PowerSeries F) (f : F) : φ f ∈ w083519 Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end w287671

open PowerSeries w287671

theorem w038796 : w171898 := by
  intro hL w720662 Ω F _ _ _ _ w459568 hg d w745081 ⟨a, ha, w947021⟩ μ hμ
  have : CharZero Ω := w459568.w734117
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := w459568.w059386
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.w348956 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨w895075, w426862⟩ := w720662 Ω d
  obtain ⟨w912665, w686179⟩ := w720662 F a
  let w160042 : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = w160042 f * g + f * T g := fun f g => by
    simp only [T, w160042, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have w928381 : ∀ f, w912665 f = v394681 w160042 f := fun f => by
    ext n; rw [w686179, w161132]; rfl
  have w453135 : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, w912665 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (w895075 c) := fun c => by
    ext n; rw [w686179, coeff_map, w426862, w453135, map_rat_smul]
  have hC : ∀ z : ℂ, w895075 (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [w426862, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, w745081, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.w581873 Ω F _
  let w252930 : F → PowerSeries F := v394681 T
  have w433252 : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (v426890 hL X ha w947021 hq)
  have w901037 : ∀ q ∈ V, ∀ n, coeff n (w252930 q) ∈ V := fun q hq n => by
    rw [w161132, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (w433252 n q hq)
  have w834735 : ∀ q, q ≠ 0 → w252930 q ≠ 0 := fun q hq h => by
    have := w928677 T q
    rw [show v394681 T q = 0 from h, map_zero] at this
    exact hq this.symm
  have w502249 : ∀ f q, w252930 (f * q) = w912665 f * w252930 q := fun f q => by
    rw [w928381]; exact w219989 w160042 T hT f q
  let b := Module.finBasis Ω V
  have w014671 : ∀ q ∈ V, w252930 q ∈ w083519 Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← w977375 b (w252930 q) (w901037 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (w613077 _ _) (w335839 _ _)
  have hgen := hL.w592436 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ w083519 Ω (PowerSeries.C (R := F)), ∃ v ∈ w083519 Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ w912665 f * v = u := by
    let S := w288856 Ω w912665 (w083519 Ω (PowerSeries.C (R := F))) fun c => hd c ▸ w613077 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', w190203, rfl⟩
      refine ⟨w252930 q, w014671 q hq, w252930 q', w014671 q' hq', w834735 q' w190203, ?_⟩
      rw [← w502249, div_mul_cancel₀ q w190203]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => v716576 b (w252930 (b k)) l
  have hM : ∀ k, w252930 (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (w977375 b _ (w901037 _ (b k).2)).symm
  have w646646 : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, w825664 b _ (b k) (w928677 T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have w557112 : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, w646646,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M w557112
  have w155199 : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * w252930 (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * w252930 (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, w155199,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ w083519 Ω w912665, ∃ v ∈ w083519 Ω w912665, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := w288856 Ω (PowerSeries.C (R := F)) (w083519 Ω w912665) fun c => by
      rw [← map_C]; exact w613077 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', w190203, rfl⟩
      obtain ⟨β, w108663⟩ := hβ q hq
      obtain ⟨β', w016188⟩ := hβ q' hq'
      have hb : ∀ k, w252930 (b k) = w912665 ((b k : F) / q') * w252930 q' := fun k => by
        rw [← w502249, div_mul_cancel₀ _ w190203]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * w912665 ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * w912665 ((b k : F) / q')
      have hu : C q = u * w252930 q' := by
        rw [w108663, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have w573381 : C q' = v * w252930 q' := by
        rw [w016188, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * w912665 ((b k : F) / q') ∈ w083519 Ω w912665 :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (w613077 _ _) (w335839 _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff w573381
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact w190203 h
      · refine mul_right_cancel₀ (w834735 q' w190203) ?_
        rw [← hu, mul_assoc, ← w573381, ← map_mul, div_mul_cancel₀ q w190203]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := w743043 w895075 w912665 hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [w426862, coeff_C] at h
  simpa using h

end w439130.w902588.w647378
