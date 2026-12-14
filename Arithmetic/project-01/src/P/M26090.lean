import P.M73263
import P.M66688
import P.M55674
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425 Matrix
open w955610 (v343061 v159054 w001567 Over w082618)
noncomputable section

theorem w502162 : w811773 := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => w819797 f.pull.toRingHom f.w338841 f.w979025 h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.w979025 p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (w819797 f.pull.toRingHom f.w338841 f.w979025 (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.v396411 h
    exact hU.v873494 ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := w955610.D.v905798 (k := κ) (y := x) (y' := f.v987712 x) (by
      rw [w001567, w001567, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.w338841).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.w506261 x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).w506261 x (f.F i)).symm

end
end w901613.w546555
