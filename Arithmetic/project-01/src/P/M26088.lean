module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open NumberField Module w681870 MeasureTheory
open scoped NNReal ENNReal

namespace w710469

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem w822379 (hs : Function.Surjective (algebraMap K F)) (m : w219925 K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.w484065 s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have w107972 : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold w219925.w484065
  simp only [w107972]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem w131663 (hL : w282408) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : w219925 K F 0, m.v703907 ∧ ∀ m' : w219925 K F 0,
      m'.v703907 ↔ ∃ a : K, m'.w876779 K F = algebraMap K F a • m.w876779 K F := by
  have hbasis : v359387 K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, w171211, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [w171211, map_one]
  have w365541 : ∀ n : w219925 K F 0,
      n.w876779 K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [w219925.w876779, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : w219925 K F 0, n.v703907 := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have w055743 : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [w822379 hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 w055743))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [w365541, w365541, hm1, ← hb, map_one, one_smul]

end w710469

public theorem w698180 : w880216 := by
  intro w748681 w184031 hN w898539 R C w512847 K _ A
  refine ⟨(w898539 K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((w898539 K A).1 h0).2
    rw [h0]
    exact w710469.w131663 w748681 hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := w512847 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, w978001, w032312, w300605, _c, hψ, w217862, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K w687479) τ u W T hg hμ even_two hτ hW hu hzar
    exact w184031 K A.v777681 F (algebraMap K w687479) ψ hψ A.dim φ₀ x₀ w217862

end w439130.w611278.Dual
