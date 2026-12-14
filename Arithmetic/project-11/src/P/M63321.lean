import P.M23768

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

theorem w731895 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def w299630 {κ : Type} (m : ℕ) (l : κ) : v973332 fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem w268840 (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    v957260 p (1 : κ → ℝ) (Finsupp.single (w299630 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, w299630, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w178314 (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (w080701.w702044 p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    w199037 p (fun _ : ι × κ => m + 1) (w080701.w702044 p)
            (map ((iterateFrobenius (w080701.w702044 p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => w317477 p (fun _ : ι × κ => m + 1) (w080701.w702044 p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  haveI : CharP (v129527 (w080701.w702044 p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (v129527 (w080701.w702044 p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (fun _ : ι × κ => m + 1) (w080701.w702044 p)).toRingHom.comp
      ((map ((iterateFrobenius (w080701.w702044 p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (v129527 (w080701.w702044 p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => w317477 p (fun _ : ι × κ => m + 1) (w080701.w702044 p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, w731895, iterateFrobenius_def, w199037, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, w199037, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem w855810 : w411754 := by
  intro N q d t u p _ R _ σ B w546357 M M₀ w403562 j₁ j₂ x i hk
  let v := w299630 (w401937 N q t) (x, i)
  have hsupp : (X v ^ p ^ w401937 N q t :
      v129527 (w080701.w702044 p) fun _ : w291855 N q d × Fin d => w401937 N q t + 1).support =
      {Finsupp.single v (p ^ w401937 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w268840 p (w401937 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ w401937 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · rw [w178314]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

end w403962.w560503.w338905
