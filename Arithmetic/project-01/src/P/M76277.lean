import P.M02337
import P.M96074
set_option autoImplicit false

namespace w341306.w776185
open MvPolynomial

theorem w286662 : v602443 → w063982 → w894234 → v556251 := by
  intro w727006 w067924 w243900 n S _ _ M d F ξ hd hF hξ w408590
  have L := w727006 n S M
  have cp : ∀ i j, Commute ((2 : ℂ) • M.c (.inr i)) (M.p' j) := fun i j =>
    (((show Commute (M.c (.inr i)) (M.c' (.inl j)) from sub_eq_zero.1 ((M.alg.w038574 _ _).trans (by simp))).sub_right (M.alg.comm _ _)).smul_right _).smul_left _
  obtain ⟨ρ, hρ⟩ := w067924 (Fin n ⊕ Fin n) (Module.End ℂ S) (Sum.elim (fun i => (2 : ℂ) • M.c (.inr i)) M.p') (by
    rintro (i | i) (j | j)
    exacts [((M.alg.comm _ _).smul_right _).smul_left _, cp i j, (cp j i).symm, (L.pp i j).2.2])
  have hp : ∀ j, ρ (X (.inr j)) = M.p' j := fun j => hρ _
  obtain ⟨q, hq, hw⟩ := w243900 n S M d F ξ (ρ.comp (rename .inl)) hd (fun i => by rw [AlgHom.comp_apply, rename_X]; exact hρ _) hF hξ w408590
  have em : M.m = ρ.comp (aeval fun i => X (.inl i) + (2 : ℂ) • X (.inr i)) := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, hρ, hp, M.w593980, v827334.p', Sum.elim_inl]
    module
  choose Φ hΦ using w991922.w301269 (ι := Fin n)
  have e : ∀ g, ρ (rename .inl g + ∑ j, X (.inr j) * Φ g j) = M.m g := fun g => by rw [em, AlgHom.comp_apply, hΦ]
  have ce : ∀ s r, Commute (M.e s) (ρ r) ∧ Commute (M.e' s) (ρ r) := fun s r =>
    ⟨w991922.w199804 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.w382967 s _).1.smul_right _, (L.f670928 s i).2.1]) r,
      w991922.w199804 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.w382967 s _).2.2.1.smul_right _, (L.f670928 s i).2.2.2]) r⟩
  obtain ⟨u, h1, h2⟩ := w991922.v537254 (ρ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* Module.End ℂ S) (fun i => M.e (.inl i)) (fun i => M.e (.inr i)) (fun i => M.e' (.inr i))
    (fun i r => (ce _ r).1) (fun i r => (ce _ r).1) (fun i r => (ce _ r).2) (fun i j => M.w133764.anti _ _) (fun i j => M.w133764.anti _ _)
    (fun i j => (M.w133764.w133764 _ _).trans (by simp)) (fun i j => (M.w133764.w133764 _ _).trans (by simp)) (fun j => X (.inr j)) (fun i => rename .inl (pderiv i F))
    (fun i => Φ (pderiv i F)) (rename .inl ξ + ∑ j, X (.inr j) * Φ ξ j) M.l M.w715953 q hq
  simp only [RingHom.coe_coe, e, hp] at h1 h2
  refine ⟨u, h1, h2.trans ?_⟩
  have lp : ∀ j v, M.l (M.p' j v) = 0 := fun j v => by
    rw [v827334.p', LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, M.w548963, sub_self, smul_zero]
  rw [AlgHom.comp_apply] at hw
  rw [← e, map_add, LinearMap.add_apply, hw, map_add, M.w421816, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [map_mul, hp, Module.End.mul_apply, lp]
end w341306.w776185
