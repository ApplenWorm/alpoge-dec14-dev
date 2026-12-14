module
public import P.M48802
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w561494 _root_.w439130.w611278.Dual

namespace w528338

theorem w782792 {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : w581457 p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have w336326 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ w336326]

theorem w434473 {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : v801307 p B b) : w581457 p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have w115057 : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff w115057 hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem w862407 (hA : w208750) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → w581457 p σ b b) : v801307 p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => w782792 hp (h σ hσ) i j

theorem w638349 : Countable w687479 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans ?_
  simp

theorem w712734 [Algebra w687479 ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin w687479 (Set.range t)) := by
  have := w638349
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le w687479 (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem w946726 [Algebra w687479 ℂ] (hA : w208750) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent w687479 t)
    (hu : AlgebraicIndependent w687479 u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap w687479 ℂ c) = algebraMap w687479 ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin w687479 (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := w712734 t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end w528338

open w528338

theorem w482641 : w997902 → w208750 → w575404 := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, w167635, -, w428092⟩ := k.w158682 K ℂ A (v929462 K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.v566686 (v929462 K)) (χ : A.v777681 →+* ℂ), v720516 σ P P → w405265 P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (w428092 ℂ (σ : ℂ →+* ℂ) (v929462 K) h).2 P χ hχ
    rw [hP] at this
    exact (w167635 P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.w039551 σ (fun c => hσ _ (hL c)) b b (w434473 hσ (𝒞.w569489 b) hb)
    exact congrArg (fun ψ : A.v777681 →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine w862407 hA hB (𝒞.w569489 _) fun σ hσ => 𝒞.w787028 σ (fun c => hσ _ (hL c)) a a ?_
    have w666776 : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (v929462 K) = v929462 K := by
      rw [← (w167635 a χ hχ).1, ← RingHom.comp_assoc, w666776]
    refine ⟨hK, (hex χ (w167635 a χ hχ).1).unique ?_ hχ⟩
    simpa [w666776] using (w428092 ℂ (σ : ℂ →+* ℂ) (v929462 K) hK).2 a χ hχ
  · intro b c hb hc
    refine w862407 hA hB (𝒞.w569489 _) fun σ hσ => ?_
    have hF : w847327 σ L := fun c => hσ _ (hL c)
    exact 𝒞.w736079 σ hF b b c c (w434473 hσ (𝒞.w569489 b) hb) (w434473 hσ (𝒞.w569489 c) hc)
  · obtain ⟨b₀, χ₀, w713276, hind, hχ₀⟩ := 𝒞.w630204
    obtain ⟨σ, w901466, hσ⟩ := w946726 hA hind hu
    have hF : w847327 σ L := fun c => w901466 _
    obtain ⟨b, κ, hκ⟩ := 𝒞.w898501 σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have w355918 : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using w713276
    have w336326 : κ ≠ 0 := fun h => w355918 (by rw [hκ', h, zero_mul])
    have w156631 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => w355918 (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.w039551 σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, w156631, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [v456095, v455516, map_div₀, hκ', mul_div_mul_left _ _ w336326]
    · rw [← hP]
      exact (w428092 ℂ (σ : ℂ →+* ℂ) (v929462 K) h).2 _ χ₀ hχ₀

end w439130.w611278.v274497
