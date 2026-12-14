module

public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w478606 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem w700101 : w888393 := by
  intro w513829 g M hM w646646 γ hγ σ ζ hζ
  obtain ⟨w926977, w832158, w543729, -, hτ⟩ := w513829 g M hM w646646 γ hγ
  refine ⟨σ.trans w926977, fun c => ζ c * w832158 (σ c),
    fun c => by rw [mul_pow, hζ, w543729, one_mul], fun τ w925897 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ w925897
  refine ⟨h, hh, fun k G hG => ?_⟩
  have w107972 : w923273 σ ζ (w078386 γ τ) = fun i => h ^ w098135 g M i *
      w923273 (σ.trans w926977) (fun c => ζ c * w832158 (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [w923273, w098135, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [w923273, w098135, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [w107972, w478606 _ hG]

end w439130.w611278
