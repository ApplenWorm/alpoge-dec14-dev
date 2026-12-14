import P.M84175

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 w848704 Scheme IsLocalRing
open scoped Classical TensorProduct

namespace v996760

theorem w131903 {F E : Type} [Field F] [Field E] (f : F →+* E) {O : ValuationSubring F} {Q : ValuationSubring E}
    (ι : O →+* Q) (hQ : ∀ a, f a ∈ Q → a ∈ O) (hι : ∀ a, (ι a : E) = f a) : IsLocalHom ι := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have h1 : (u : E) * f a = 1 := hι a ▸ congrArg Subtype.val hu
  have h2 : (a : F)⁻¹ ∈ O := hQ _ (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_left h1]; exact u.2)
  exact .of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).1 (right_ne_zero_of_mul_eq_one h1))))⟩

theorem v301926 {Q : ValuationSubring w687479} {z : w687479} (hz : z ∉ Q) (a b : Q) :
    (∃ q : ℕ, (q : ResidueField Q) = 0 ∧ residue Q a ^ q = residue Q a) ∧ (¬IsUnit a → b ≠ 0 → ∃ n, b ∣ a ^ n) := by
  let E := IntermediateField.adjoin ℚ ({z, a.1, b.1} : Set w687479)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField E := {}
  have m : ∀ x ∈ ({z, a.1, b.1} : Set w687479), x ∈ E := fun x hx => IntermediateField.subset_adjoin _ _ hx
  obtain ⟨_, _⟩ := w054894 E (Q.comap (algebraMap E w687479)) fun h => hz (h.ge (ValuationSubring.mem_top ⟨z, m z (by simp)⟩))
  obtain ⟨j, _, ⟨a', ha⟩, b', hb⟩ : ∃ j : Q.comap (algebraMap E w687479) →+* Q, IsLocalHom j ∧ a ∈ j.range ∧ b ∈ j.range :=
    ⟨((algebraMap E w687479).comp (ValuationSubring.subtype _)).codRestrict Q fun x => x.2,
      w131903 (algebraMap E w687479) _ (fun _ => id) fun _ => rfl, ⟨⟨⟨_, m a (by simp)⟩, a.2⟩, rfl⟩, ⟨⟨_, m b (by simp)⟩, b.2⟩, rfl⟩
  rw [← ha, ← hb]
  refine ⟨?_, fun h1 h2 => ?_⟩
  · have := Fintype.ofFinite (ResidueField (Q.comap (algebraMap E w687479)))
    exact ⟨_, by simpa only [map_natCast, map_zero] using congrArg (ResidueField.map j) (FiniteField.cast_card_eq_zero _),
      by simpa using congrArg (ResidueField.map j) (FiniteField.pow_card (residue _ a'))⟩
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Q.comap (algebraMap E w687479))
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := b') (fun h => h2 (by simp [h])) hπ
    have h3 : π ∣ a' := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ fun h : IsUnit a' => h1 (h.map j))
    exact ⟨n, map_pow j a' n ▸ map_dvd j (hn.dvd.trans (pow_dvd_pow_of_dvd h3 n))⟩

variable {B : Type} [CommRing B]

theorem v709014 (I p : Ideal B) [p.IsPrime] (x : B) (h : ∀ (n : ℕ), ∀ s ∉ p, x ^ n * s ∉ I) :
    ∃ q : Ideal B, q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ x ∉ q := by
  obtain ⟨q, h1, h2, h3⟩ := I.exists_le_prime_disjoint (.powers x ⊔ p.primeCompl) (Set.disjoint_right.2 fun y hy => by
    obtain ⟨_, ⟨n, rfl⟩, s, hs, rfl⟩ := Submonoid.mem_sup.1 hy
    exact h n s hs)
  exact ⟨q, h1, h2, fun s hs => by_contra fun h => Set.disjoint_left.1 h3 hs (Submonoid.mem_sup_right h),
    fun h => Set.disjoint_left.1 h3 h (Submonoid.mem_sup_left (Submonoid.mem_powers x))⟩

theorem w473136 [IsDomain B] [IsNoetherianRing B] {k : Type} [Field k] (δ : Derivation ℤ B B) (e : B →+* k) {π : B}
    (h0 : δ ≠ 0) (w837908 : π ≠ 0) (h1 : δ π = 0) (h2 : e π = 0) (h3 : (Ideal.span {π}).IsRadical)
    (h4 : ∀ a : k, ∃ q : ℕ, (q : k) = 0 ∧ a ^ q = a) :
    (∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∈ q ∧ ∃ x ∉ q, e x = 0) ∧
      ∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∉ q ∧ ∃ b ∈ q, b ≠ 0 := by
  have := RingHom.ker_isPrime e
  obtain ⟨x, hx, hx'⟩ : ∃ x, e x = 0 ∧ ∀ s w, e s ≠ 0 → s * x ≠ π * w := by
    by_contra! h
    let R := Localization.AtPrime (RingHom.ker e)
    have : IsNoetherianRing R := IsLocalization.isNoetherianRing (RingHom.ker e).primeCompl _ ‹_›
    have m : ∀ b c, e b = 0 → algebraMap B R (b * δ c) ∈ maximalIdeal R • Ideal.span (.range fun b => algebraMap B R (δ b)) :=
      fun b c hb => map_mul (algebraMap B R) b _ ▸ Submodule.smul_mem_smul
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker e) b).2 hb) (Ideal.subset_span ⟨c, rfl⟩)
    have h5 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _)
      (Ideal.span_le (s := .range fun b => algebraMap B R (δ b)).2 ?_) (maximalIdeal_le_jacobson _)
    · exact h0 (Derivation.ext fun b => IsLocalization.injective R (RingHom.ker e).primeCompl_le_nonZeroDivisors
        ((Ideal.span_eq_bot.1 h5 _ ⟨b, rfl⟩).trans (map_zero _).symm))
    rintro _ ⟨b, rfl⟩
    obtain ⟨q, w087246, w105579⟩ := h4 (e b)
    have w358612 : e (b ^ q - b) = 0 := by rw [map_sub, map_pow, w105579, sub_self]
    obtain ⟨s, w, s1, s2⟩ := h _ w358612
    have w624511 : s * δ b = (s * q * b ^ (q - 1)) * δ b + (b ^ q - b) * δ s - π * δ w := by
      have := congrArg δ s2
      simp only [Derivation.leibniz, map_sub, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul] at this
      linear_combination -this
    refine (Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff R (RingHom.ker e) s).2 s1)).1 ?_
    rw [← map_mul, w624511, map_sub, map_add]
    exact sub_mem (add_mem (m _ _ (by simp [w087246])) (m _ _ w358612)) (m _ _ h2)
  obtain ⟨p, p1, p2, w042049, w182631⟩ := v709014 (.span {π}) (RingHom.ker e) x fun n s hs h => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (h3 ⟨n + 1, show (s * x) ^ (n + 1) ∈ _ by
      rw [show (s * x) ^ (n + 1) = s ^ n * x * (x ^ n * s) by ring]; exact Ideal.mul_mem_left _ _ h⟩)
    exact hx' s w hs hw
  refine ⟨⟨p, p1, w042049, p2 (Ideal.subset_span rfl), x, w182631, hx⟩, ?_⟩
  obtain ⟨b, w747348, w583709⟩ := Set.not_subset.1 (mt (Ideal.subset_union_prime_finite (f := id) (I := RingHom.ker e)
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B (.span {π})) ⊤ ⊤ fun i h _ _ => h.1.1).1
      fun ⟨i, h, h'⟩ => w182631 (h.2 ⟨p1, p2⟩ (w042049.trans h') (h' hx)))
  have w462446 : ∀ u, b * u ∈ Ideal.span {π} → u ∈ Ideal.span {π} := fun u hu => h3 (Ideal.sInf_minimalPrimes.le
    (Ideal.mem_sInf.2 fun {i} h => (h.1.1.mem_or_mem (h.1.2 hu)).resolve_left fun h' => w583709 (Set.mem_biUnion h h')))
  obtain ⟨q, w087246, w105579, w358612, w862949⟩ := v709014 (.span {b}) (RingHom.ker e) π fun n s hs h => by
    induction n with
    | zero => exact hs ((Ideal.span_singleton_le_iff_mem _).2 w747348 (by simpa using h))
    | succ n ih =>
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (w462446 u (Ideal.mem_span_singleton.2 ⟨π ^ n * s, by rw [← hu]; ring⟩))
      exact ih (Ideal.mem_span_singleton.2 ⟨w, mul_left_cancel₀ w837908 (by linear_combination hu)⟩)
  exact ⟨q, w087246, w358612, w862949, b, w105579 (Ideal.subset_span rfl), fun h => w182631 (p2 (w462446 x (by simp [h])))⟩

end v996760

theorem v113546 : v887503 := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι
  have := (w054894 F O hO).1
  have := v996760.w131903 (algebraMap F w687479) ι (fun a => (hQ a).1) hι
  obtain ⟨z, hz⟩ : ∃ z, z ∉ O := not_forall.1 fun h => hO (eq_top_iff.2 fun z _ => h z)
  have rk := v996760.v301926 (mt (hQ z).1 hz)
  refine ⟨fun p hp => or_iff_not_imp_left.2 fun h => (le_maximalIdeal hp.ne_top).antisymm fun a ha => ?_,
    fun B θ S e he π hπ => ?_⟩
  · obtain ⟨b, w747348, w583709⟩ := p.ne_bot_iff.1 h
    obtain ⟨n, hn⟩ := (rk a b).2 ha w583709
    exact hp.mem_of_pow_mem n (p.mem_of_dvd hn w747348)
  have := S.fin
  have := S.w348245
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  let δ : Derivation ℤ B B := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun b => ⟨_, S.w050415 _ b.2⟩)
    fun a b => Subtype.ext (by simp [add_div]))) fun a b => Subtype.ext (by simp [add_div, mul_div_assoc])
  obtain ⟨⟨p, p1, p2, w042049, x, w182631, w682313⟩, q, w087246, w105579, w358612, w862949⟩ := v996760.w473136 δ e (π := algebraMap O B π) (fun h => by
      have h1 : ∀ b : B, d (algebraMap B K₀ b) = 0 := fun b =>
        (div_eq_zero_iff.1 (congrArg Subtype.val (DFunLike.congr_fun h b))).resolve_right S.ne
      obtain ⟨t, ht⟩ := hx
      have h2 := hd t
      obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B) t
      have w579066 : algebraMap B K₀ w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      rw [ht, X.hD, w599716.w436264 d w579066 (div_mul_cancel₀ _ w579066) (h1 u) (h1 w), map_zero] at h2
      exact one_ne_zero h2)
    (fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K₀)).1 (congrArg Subtype.val h))))
    (Subtype.ext (div_eq_zero_iff.2 (.inl (d.map_algebraMap π))))
    ((he π).trans ((residue_eq_zero_iff _).2 fun h => hπ.not_isUnit (isUnit_of_map_unit ι π h)))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using w256676.v115335 O B S.red)
    fun a => by obtain ⟨a, rfl⟩ := residue_surjective a; exact (rk a 0).1
  exact ⟨⟨p, p1, p2.lt_of_ne fun h => w182631 (h.ge w682313), w042049⟩, q, w087246, w105579, q.ne_bot_iff.2 w862949, w358612⟩

end w439130.w893729.v240138
