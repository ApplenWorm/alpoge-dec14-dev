module

public import P.M82324

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section w930170

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma w241310 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x * y) = w698702 w x + w698702 w y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w978745 (x : K) (n : ℕ) : w698702 w (x ^ n) = n * w698702 w x := by
  simp [w698702, WithZero.log_pow]

private lemma w158571 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    w698702 w (∏ i ∈ s, f i) = ∑ i ∈ s, w698702 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w698702]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, w241310 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end w930170

private lemma w684110 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := by
  simp [w420111, baseChange, map_c₄, map_Δ]

theorem w453564 : w717131 := by
  classical
  intro w419093 w589554 w323237 w422377 w109318 F _ _ W p L hΔ hp hp3 hfin w779677 hpL hL v w573381
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, w472461, hdvd⟩ := w589554 F L v
  obtain ⟨E, ⟨w849332, -⟩, w728137⟩ := w109318 F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine w323237 F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have w701094 : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E w849332]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    w422377 L (W.baseChange L) p (T u) w701094 hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = w546650 (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have w902899 : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : w546650 _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact w419093 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using w728137
  have w401770 (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * w698702 v (p : F)) +
      ∑ u ∈ univ.erase 0, w698702 w (ρ u) = 0 := by
    have := congrArg (w698702 w) w902899
    have w683248 : w698702 w (p : L) = e * w698702 v (p : F) := by
      rw [← w472461, map_natCast]
    rw [w241310 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 w401770),
      w978745, w158571 w _ _ w401770, w683248] at this
    simpa [Nat.cast_sub hp.one_le, w698702] using this
  have hj : w698702 w (w420111 (W.baseChange L)) = e * w698702 v (w420111 W) := by
    rw [w684110, w472461]
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd w779677))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    w903077.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have w462557 : w698702 w (w420111 (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) w573381
  by_cases w740289 : ∃ u ∈ univ.erase 0, ¬ w698702 w (ρ u) ≤ (p - 1) * (e * w698702 v (w420111 W))
  · obtain ⟨u, hu, hlt⟩ := w740289
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 w462557
    rw [← hρ, hj] at h
    have w157548 : (p : ℤ) ∣ (p - 1) * (e * w698702 v (w420111 W)) :=
      ⟨-w698702 w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases w903077.dvd_or_dvd w157548 with h1 | h2
    · exact absurd h1 hpp
    · exact (w903077.dvd_or_dvd h2).resolve_left hpe
  · push Not at w740289
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ w740289
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end w387988
