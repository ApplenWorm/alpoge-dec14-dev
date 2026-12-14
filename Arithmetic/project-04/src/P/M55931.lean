module
public import P.M39924
public import P.M49128

@[expose] public section

namespace w387988.v622112


open Polynomial Filter

private lemma w275029 {Q : ℂ[X][X]} {x : ℂ} {e : ℕ}
    (w157548 : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (i : ℕ) :
    Q.coeff i = (X - C x) ^ ((Q.natDegree - i) * e) *
      (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)) := by
  have hm : ((X - C x) ^ ((Q.natDegree - i) * e)).Monic := (monic_X_sub_C x).pow _
  have h := modByMonic_add_div (Q.coeff i) ((X - C x) ^ ((Q.natDegree - i) * e))
  rw [(modByMonic_eq_zero_iff_dvd hm).2 (w157548 i), zero_add] at h
  exact h.symm

theorem w038684 {Q : ℂ[X][X]} (hQ : Q.Monic) {x z₀ : ℂ} {e : ℕ}
    {J : ℂ → ℂ} (w513829 : ContinuousAt J z₀) (hJx : J z₀ = x)
    (w173942 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, J z ≠ x)
    {ι : Type*} [Fintype ι] {F H : ι → ℂ → ℂ} (hH : ∀ k, ContinuousAt (H k) z₀)
    (hF : ∀ᶠ z in nhds z₀, ∀ k, F k z = (J z - x) ^ e * H k z)
    (w728137 : ∀ᶠ z in nhds z₀, Q.map (evalRingHom (J z)) = ∏ k, (X - C (F k z)))
    (w157548 : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (k₀ : ι) :
    (w147784 Q x e).IsRoot (H k₀ z₀) := by
  let g : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (Q.natDegree + 1),
    (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i
  have hg : Tendsto g (nhds z₀) (nhds (g z₀)) :=
    tendsto_finsetSum _ fun i _ =>
      ((Polynomial.continuous _).continuousAt.comp w513829).mul ((hH k₀).pow i)
  have w579418 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, g z = 0 := by
    filter_upwards [w173942, eventually_nhdsWithin_of_eventually_nhds hF,
      eventually_nhdsWithin_of_eventually_nhds w728137] with z hz w164261 hpz
    have ht : J z - x ≠ 0 := sub_ne_zero.2 hz
    have w432456 : (Q.map (evalRingHom (J z))).eval (F k₀ z) = 0 := by
      rw [hpz, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)
    rw [eval_map, eval₂_eq_sum_range, w164261 k₀] at w432456
    have key : ∀ i ∈ Finset.range (Q.natDegree + 1),
        (evalRingHom (J z)) (Q.coeff i) * ((J z - x) ^ e * H k₀ z) ^ i =
          (J z - x) ^ (Q.natDegree * e) *
            ((Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i) := by
      intro i hi
      have w759487 : i ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      conv_lhs => rw [w275029 w157548 i]
      simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hde : Q.natDegree * e = (Q.natDegree - i) * e + e * i := by
        rw [mul_comm e i, ← add_mul, Nat.sub_add_cancel w759487]
      rw [hde, pow_add, mul_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at w432456
    exact (mul_eq_zero.1 w432456).resolve_left (pow_ne_zero _ ht)
  have h0 : g z₀ = 0 :=
    tendsto_nhds_unique (hg.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (w579418.mono fun z hz => hz.symm))
  rw [IsRoot.def, w147784, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  simpa only [g, hJx] using h0

end w387988.v622112
