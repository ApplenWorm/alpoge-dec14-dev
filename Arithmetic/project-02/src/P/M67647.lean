import P.M63488

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

theorem w355351 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (v574918 r) ℤ) :
    w199037 p (w049505 r m) K (map (Int.castRingHom K) f) =
      ((aeval (w317477 p (w049505 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (v129527 K (w049505 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (v129527 K (w049505 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (w049505 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (v129527 K (w049505 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (w317477 p (w049505 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((w199037 p (w049505 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (v129527 K (w049505 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (w317477 p (w049505 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, w199037, w049505, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def v515891 (m : ℕ) (j : Fin 7) : v973332 (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem w836731 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    v957260 p (1 : Fin 7 → ℝ) (Finsupp.single (v515891 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, v515891, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w095574 : w633485 := by
  intro p _ r m k j hk
  haveI : CharP (w357961.w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w357961.w080701.w702044 p)).injective p
  let v := v515891 m j
  have hsupp : (X v ^ p ^ m : v129527 (w357961.w080701.w702044 p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w836731 p m j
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
  · rw [w355351]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

end w439130.A
