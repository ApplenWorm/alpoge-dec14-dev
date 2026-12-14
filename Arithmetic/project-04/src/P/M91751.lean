module
public import P.M08695
public import P.M41105
public import P.M11482

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem w463137 (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem w638792 (f : Frame W p L) (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : w266749 (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (w481434 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (w177084 (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      w565881 (τ : ℂ →+* ℂ) h (w778996 (W.map (f.ι.comp a)) Λ (c * w030968 p v (f.τ a))) =
        w778996 (W.map (f.ι.comp a)) Λ (c * w030968 p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (w760597 : w266749 (W.map (f.ι.comp b)) Λ)
      (w037732 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (w177084 (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        w565881 (τ : ℂ →+* ℂ) h₂
            (w778996 (W.map (f.ι.comp a)) Λ (c * w030968 p v (f.τ a))) =
          w778996 (W.map (f.ι.comp b)) Λ (c * w030968 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl w760597 w037732 h₂
    exact w992053 f hj hj' hp s a τ hτ hΛ hc w481434 w760597 hc w037732 h₂
  exact key a hsa hΛ w481434 h

theorem w515688 {B : ℕ → ℕ} (hB : w873721 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728) (w672386 : w182528 W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ w503992 (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.w196243
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, w481434⟩ := w201198 f hΔ a
  obtain ⟨e, ⟨he, -⟩, w000881⟩ := w446935 (f.τ a) p hΛ hc w481434
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine w268682 hB hΔ w672386 (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h w855932
  obtain ⟨s, hs⟩ := w463137 f.w196243 f.ι τ
  have w944985 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (w855932 ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s w944985
  obtain ⟨ε, -, hε⟩ := w638792 f hj hj' hp s a hsa τ hs hΛ hc w481434 h
  have h1 := hε (Pi.single 0 1)
  rw [← w000881, ← w000881] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end w387988.v622112
