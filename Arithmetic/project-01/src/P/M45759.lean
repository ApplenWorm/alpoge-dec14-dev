module
public import P.M53833
public import P.M04009

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain w681870 w897831

public theorem w997369 : w496508 := by
  intro K₀ L K F _ _ _ _ _ _ a ψ w005232 g s w O T v w221939 hch w156263 hvc cut
  classical
  have w772319 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, w974735⟩ := K₀.w539082 L K F a ψ w005232
  have w523915 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : w687479), (S : Set F) ⊆ K₁ ∧
      algebraMap w687479 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → w849446 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* w687479 := algebraMap L₁ w687479
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, w264725⟩ := w974735 L₁ b a' hab
    obtain ⟨ψ', w754823, w943461, hrange⟩ := w264725 K' hK'
    obtain ⟨w', hw'⟩ := w965236 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have w448920 : w886516 w w' := w319734 hab w221939 hw'
    have w118537 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, w943461]
    have w263956 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, w754823.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, w483853, w762077⟩ := w571840.w418113 L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' w448920
      (fun x => by rw [Valuation.comap_apply, w118537]; exact w772319 x)
      (fun c => by rw [Valuation.comap_apply, w263956]; exact hw' c)
    rw [Valuation.comap_apply, w263956] at hr1
    simp only [Valuation.comap_apply, w263956] at w483853
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := w483853 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [w263956, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | w143865
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n w143865] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ w849446 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, w943461]
        exact ⟨(w772319 o).2 ho, w624053 w005232 hch (fun z hz => (w772319 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, w754823.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), w721422 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have w033726 : Set.range a' = (L₁ : Set w687479) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, w033726]
      exact hS
    · rw [← RingHom.comp_apply, w754823.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact w483853 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, w500833⟩ := w762077 y hx1
      simp only [Valuation.comap_apply] at hvt
      have w846707 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have w157548 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← w500833, map_mul, mul_inv_cancel_right₀ w846707]
      rw [w157548]
      exact (hA z hz).2.mul ((hA t ht).2.v308409 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.w009575 L K F a ψ w005232 g 1 T).1).1 w156263, fun i => (w772319 _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, w452736, w237831, w483853, -⟩ := w523915 S
    exact ⟨K₁, π, hS, hπ, w452736, w237831, w483853⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := w523915 {f}
    exact hfr f (hS (by simp)) hf

end w439130.w611278.w561494
