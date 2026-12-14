module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial
open scoped NNReal ENNReal

namespace w230739

section w738162
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem v525716 {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : v489398 L φ x = v489398 L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [v489398, exteriorPower.zeroEquiv_ιMulti] using this

theorem w913398 {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : w620455 L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end w738162

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem w744370 (a : K →+* w687479) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* w687479, w475692 a ψ ∧ w041200 (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* w687479 := a.comp e.symm.toRingHom
  have w313463 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have w774950 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => w313463 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap w687479 w687479).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent w687479 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent w687479 (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero w774950, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [v489398, inv_mul_cancel₀ w774950]

theorem w719988 (hs : Function.Surjective (algebraMap K E)) : v359387 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem w573945 (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ v619793 w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end w230739

open w230739 in
public theorem w711399 : w997902 → w941874 → w783048 → w934082 := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := w744370 (algebraMap K w687479) hs h0 (m.coeff : A.v777681)
    (fun j => (m.coord j : A.v777681)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have w488929 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K w687479 d := RingHom.congr_fun hψ.1
  let _ : Algebra w687479 ℂ := (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : w040142 s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap w687479 ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.v777681 →+* ℂ := (algebraMap w687479 ℂ).comp ψ
  let B := Subfield.closure (Set.range (v929462 K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => w573945 w B y hy)
    A.v777681 0 Fin.elim0 ζ (w719988 hs) (RingHom.ext fun d => by simp [ζ, w488929])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, w488929]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.v777681 c * m.coeff ∈ O := by
    refine w913398 (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.v777681 (m.coord j : A.v777681)) ?_
    simpa [w219925.w876779, smul_smul] using hreg
  have h1 : s.v (algebraMap K w687479 c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, w488929] using this
  simp only [w922246, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨w573381, T₀, χ, -, e, rfl⟩ := ht
  have hχ := v525716 h0 e
  have w094524 : v χ = s.v χ := by simpa using w573381.const χ
  rw [← hχ, map_mul] at *
  rw [w094524, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end w439130.w611278.v274497
