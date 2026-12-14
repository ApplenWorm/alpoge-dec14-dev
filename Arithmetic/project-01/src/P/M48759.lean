import P.M04345
import P.M92338
import P.M82723

set_option linter.unusedSectionVars false
namespace v790910

open NumberField w217432
variable {K : w870640} [NumberField K]

theorem w153490 (w : w793557 K) : Nonempty (v200799 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, w683248, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* PadicAlgCl p := (IsAlgClosed.lift : w340002 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 w340002) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 w340002))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 w340002), R.IsPrime → (p : 𝓞 w340002) ∈ R → ∀ n : ℤ,
      (n : 𝓞 w340002) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 w911673 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using w911673))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 w340002) ∈ w450404.w641148 e := by
    change ‖e ((p : 𝓞 w340002) : w340002)‖ < 1
    rw [show ((p : 𝓞 w340002) : w340002) = p from map_natCast (algebraMap (𝓞 w340002) w340002) p, map_natCast,
      w711555.w623558]
  have w066881 : (p : 𝓞 w340002) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at w683248
  obtain ⟨g, hg⟩ := w171972.w855205 ℚ (w450404.w641148 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime w066881])
  exact ⟨⟨p, e.comp (g : w340002 →+* w340002), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem v200799.w093269 {w : w793557 K} (E : v200799 w) (n : ℤ) : w385141 w n ↔ (E.p : ℤ) ∣ n := by
  rw [w385141, E.above, show (((n : 𝓞 K) : K) : w340002) = n from map_intCast (algebraMap (𝓞 K) w340002) n,
    map_intCast, w711555.w268076, Padic.norm_intCast_lt_one_iff]

theorem w141057 {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (w793557 K), (∀ w, w ∈ S ↔ w385141 w n) ∧
    ∏ w ∈ S, v558972 w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : w793557 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, w385141, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end v790910
