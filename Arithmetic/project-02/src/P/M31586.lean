import P.M84688

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

@[simp] theorem w877939 {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (y : R⸨X⸩) :
    w730568 τ y = y.map τ := rfl

theorem w030700 {F K : Type} [Field F] [Field K] (J : K →+* F⸨X⸩) (O : Subring F) (R : Subring K) {s u : K}
    (hs : J s = HahnSeries.single 1 1) (hu : u ∈ R) (hu0 : ∃ e ∈ O, e * (J u).coeff 0 = 1)
    (hR : ∀ f ∈ R, 0 ≤ (J f).order ∧ (J f).coeff 0 ∈ O) (hO : ∀ a ∈ O, ∃ c ∈ R, J c = HahnSeries.single 0 a)
    (w157548 : ∀ f ∈ R, (J f).coeff 0 = 0 → u * f / s ∈ R) :
    ∃ E : R →+* O⸨X⸩, ∀ f, (E f).map O.subtype = J f := by
  obtain ⟨e, he, he1⟩ := hu0
  obtain ⟨b, hb, hbe⟩ := hO e he
  have hs0 : s ≠ 0 := fun h => by simpa [h] using hs.symm
  have hneg : ∀ f ∈ R, ∀ n < 0, (J f).coeff n = 0 := fun f hf n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le (hR f hf).1)
  have w573381 : Valued.v (J (1 - b * u)) ≤ WithZero.exp (-1 : ℤ) :=
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F |>.2 fun n hn => by
      rcases (show n ≤ 0 by omega).eq_or_lt with rfl | h
      · simp [hbe, he1]
      · exact hneg _ (R.sub_mem R.one_mem (R.mul_mem hb hu)) n h
  have key : ∀ n : ℕ, ∀ f ∈ R, (J f).coeff n ∈ O := fun n => by
    induction n with
    | zero => exact fun f hf => (hR f hf).2
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, hcf⟩ := hO _ (hR f hf).2
      have hg := R.sub_mem hf hc
      have h1 := ih _ (R.mul_mem (R.mul_mem (R.sum_mem fun i (_ : i ∈ Finset.range (n + 2)) =>
        R.pow_mem (R.sub_mem R.one_mem (R.mul_mem hb hu)) i) hb) (w157548 _ hg (by simp [hcf])))
      have h2 : (J (f - c) * J (1 - b * u) ^ (n + 2)).coeff (n + 1) = 0 :=
        (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F (D := (n + 2 : ℕ))).1 (by
          rw [map_mul, map_pow]
          refine (mul_le_mul' ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F (D := 0)).2 (hneg _ hg))
            (pow_le_pow_left' w573381 _)).trans_eq ?_
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
          simp) _ (by omega)
      have h3 := geom_sum_mul_neg (1 - b * u) (n + 2)
      set w := ∑ i ∈ Finset.range (n + 2), (1 - b * u) ^ i
      have h4 : f = c + ((f - c) * (1 - b * u) ^ (n + 2) + s * (w * b * (u * (f - c) / s))) := by
        field_simp
        linear_combination (c - f) * h3
      rw [h4, map_add, map_add, map_mul, map_pow, map_mul J s, hs, hcf, HahnSeries.coeff_add, HahnSeries.coeff_add,
        Nat.cast_succ, h2, HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_of_ne (by omega)]
      simpa only [zero_add, one_mul] using h1
  have hinj : Function.Injective (w730568 O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have hm : ∀ f : R, J f ∈ (w730568 O.subtype).range := fun f =>
    ⟨⟨fun n => ⟨(J f).coeff n, (le_or_gt 0 n).elim (fun h => Int.toNat_of_nonneg h ▸ key _ f f.2)
      fun h => (hneg f f.2 n h).symm ▸ O.zero_mem⟩, (J f).isPWO_support.mono fun n h h' => h (Subtype.ext h')⟩, rfl⟩
  let i := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  exact ⟨i.symm.toRingHom.comp ((J.comp R.subtype).codRestrict _ hm), fun f =>
    congrArg Subtype.val (i.apply_symm_apply ⟨J f, hm f⟩)⟩

end w439130.w705092.Field
