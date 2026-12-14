import P.M85888

noncomputable section
namespace w439130.F
open NumberField Module IsDedekindDomain w439130.v896959

namespace w585551
variable {F : Type} [Field F] [NumberField F]

def wt (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
theorem w716387 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ wt v := Real.log_natCast_nonneg _
def w839332 (x : F) (v : HeightOneSpectrum (𝓞 F)) : Prop := v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1

theorem v570682 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) ≤ 1 := v.valuation_le_one a
theorem v356439 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) < 1 ↔ a ∈ v.asIdeal :=
  v.valuation_lt_one_iff_mem a
theorem v994837 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) = 1 ↔ a ∉ v.asIdeal := by
  rw [← v356439, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (v570682 v a) h⟩

theorem w213223 {y : 𝓞 F} (hy : y ≠ 0) : ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v w573381 =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 w573381)⟩

open Classical in
theorem w613613 (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, w839332 x v → v ∈ T) :
    finrank ℚ F * w351061.w647290 x = ∑ v ∈ T, if w839332 x v then wt v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have e : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) = if w839332 x v then wt v else 0 := fun v =>
    finsum_eq_if (p := w839332 x v) (x := wt v)
  rw [w351061.w647290, mul_div_cancel₀ _ hd, finsum_congr e]
  refine finsum_eq_sum_of_support_subset _ fun v w573381 => h v ?_
  by_contra hb
  exact w573381 (if_neg hb)

open Classical in
theorem w719258 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then wt v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun w513829 => mt Ideal.absNorm_eq_zero_iff.1 w513829
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v w573381 => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 w573381).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, wt v = Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v w573381 => (h3 v w573381).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

open Classical in
theorem w415874 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    w538677 (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then wt v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), wt v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal), Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, w538677]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

theorem w452574 (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F} (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔ v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have h0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq h0, div_eq_one_iff_eq h0]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem w724992 {a c : 𝓞 F} (hc : c ≠ 0) {v : HeightOneSpectrum (𝓞 F)} (h : w839332 ((a : F) / c) v) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  have h1 := (v994837 v a).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := (v994837 v (c - a)).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := (v994837 v c).2 fun h => hn (v.asIdeal.mul_mem_left _ h)
  rcases h with h | h
  · exact h ((w452574 v hc).1.2 (h1.trans h3.symm))
  · exact h ((w452574 v hc).2.2 (h2.trans h3.symm))
end w585551
open w585551

theorem w822795 : w043987 := by
  classical
  intro F _ _ a c ha hc hb
  obtain ⟨T, hT⟩ := w213223 (mul_ne_zero (mul_ne_zero ha hb) hc)
  have w513829 : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hc (Ideal.span_eq_bot.1 h c (by simp))
  have h1 := w415874 (y := a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := w415874 (y := c - a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := w415874 (y := c) fun v h => hT v (v.asIdeal.mul_mem_left _ h)
  have h4 := w719258 w513829 T (P := fun v => Ideal.span {a, c} ≤ v.asIdeal) fun _ h => h
  rw [w613613 _ fun v h => hT v (w724992 hc h)]
  refine (add_le_add (add_le_add h1 h2) h3).trans
    (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := w716387 v
  by_cases hj : Ideal.span {a, c} ≤ v.asIdeal
  · rw [if_pos hj]
    split_ifs <;> linarith
  have hac : a ∈ v.asIdeal → c ∈ v.asIdeal → False := fun x y => hj (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [x, y]))
  rw [if_neg hj]
  by_cases pa : a ∈ v.asIdeal
  · have pc : c ∉ v.asIdeal := hac pa
    have pb : c - a ∉ v.asIdeal := fun h => pc (by simpa using v.asIdeal.add_mem h pa)
    have w757149 : w839332 ((a : F) / c) v := .inl fun h =>
      (v994837 v a).1 (((w452574 v hc).1.1 h).trans ((v994837 v c).2 pc)) pa
    rw [if_pos pa, if_neg pb, if_neg pc, if_pos w757149]
    linarith
  by_cases pc : c ∈ v.asIdeal
  · have pb : c - a ∉ v.asIdeal := fun h => pa (by simpa using v.asIdeal.sub_mem pc h)
    have w757149 : w839332 ((a : F) / c) v := .inl fun h =>
      (v994837 v c).1 (((w452574 v hc).1.1 h).symm.trans ((v994837 v a).2 pa)) pc
    rw [if_neg pa, if_neg pb, if_pos pc, if_pos w757149]
    linarith
  by_cases pb : c - a ∈ v.asIdeal
  · have w757149 : w839332 ((a : F) / c) v := .inr fun h =>
      (v994837 v (c - a)).1 (((w452574 v hc).2.1 h).trans ((v994837 v c).2 pc)) pb
    rw [if_neg pa, if_pos pb, if_neg pc, if_pos w757149]
    linarith
  · rw [if_neg pa, if_neg pb, if_neg pc]
    split_ifs <;> linarith

end w439130.F
