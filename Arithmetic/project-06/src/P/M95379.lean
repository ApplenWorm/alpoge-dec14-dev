import P.M29530

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119.w851393 (v224228)

namespace w633485

theorem w237516 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (w667447 r) (WittVector p K)) :
    w199037 p (w049505 r m) K (map (v224228 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (v129527 K (w049505 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (v129527 K (w049505 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (w049505 r m) K).toRingHom.comp (map (v224228 p K m)) =
      (iterateFrobenius (v129527 K (w049505 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [v224228, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [w199037, iterateFrobenius_def, WittVector.constantCoeff_apply, w049505]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem w001762 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : v973332 (fun _ : ι => m + 1))
    (w573381 : v.1.2 = 0) : v957260 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, nsmul_eq_mul, Nat.cast_pow, w573381, zero_add]
  field_simp
  ring

end w633485

open w633485 in
theorem w095574 : w633485 := by
  intro p _ K _ _ r m k ρ j hk
  let v : v973332 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w001762 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · rw [w237516]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

end w439130.w906888.w042895.w851393
