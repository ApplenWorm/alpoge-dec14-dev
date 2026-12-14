import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
namespace w675311

namespace w172155
variable {N : ℕ}
theorem w443571 {P : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : P.IsHomogeneous d) (t : ℂ) (x : Fin N → ℂ) : eval (t • x) P = t ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  rw [← not_not.1 (mt h.coeff_eq_zero (mem_support_iff.1 m)), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
theorem v804236 {f : MvPolynomial (Fin N) ℂ} {z : Fin N → ℂ} {n : ℕ} {c : ℂ} (h : ∀ t : ℂ, t ≠ 0 → eval (t • z) f = t ^ n * c) : eval z (homogeneousComponent n f) = c := by
  have e : ∑ m ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial m (eval z (homogeneousComponent m f)) = Polynomial.monomial n c :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => by
      change Polynomial.eval t _ = Polynomial.eval t _
      rw [Polynomial.eval_monomial, mul_comm, ← h t ht, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.eval_monomial, w443571 (homogeneousComponent_isHomogeneous m f), mul_comm])
  have := congrArg (Polynomial.coeff · n) e
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true, Finset.mem_range] at this
  rw [← this]
  split_ifs with a
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
end w172155

theorem w901650 : w274341 → v717320 → w143681 → w844654 := by
  intro _ w293067 w797567 N c d J _ G ξ Y hG w942729 ho hY
  have cs : ∀ t : ℂ, t ≠ 0 → ∀ x ∈ v439092 G, t • x ∈ v439092 G := fun t ht x hx => ⟨smul_ne_zero ht hx.1, fun j => by rw [w172155.w443571 (hG j), hx.2, mul_zero]⟩
  have ex : ∀ i l, ∃ e : ℕ, ∀ e' ≥ e, ∃ f, ∀ z ∈ v439092 G, eval z f = eval z (X l ^ e') * Y i z := fun i l => by
    have sub : Metric.sphere 0 1 ∩ {x | ∀ j, eval x (G j) = 0} ⊆ v439092 G := fun x hx => ⟨fun e => by simpa [e] using hx.1, hx.2⟩
    obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : Fin N → ℂ) 1).inter_right (t := {x | ∀ j, eval x (G j) = 0}) (by
      rw [Set.setOf_forall]; exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)).exists_bound_of_continuousOn (f := Y i)
        (ContinuousOn.mono (fun x hx => (ho i x hx).elim fun g h => h.1.continuousAt.continuousWithinAt.congr_of_eventuallyEq h.2 (h.2.self_of_nhdsWithin hx)) sub)
    have := w797567 N c 1 J G (Y i) |B| w942729 (ho i) fun x hx => by
      have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx.1
      have t0 : ((‖x‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast x0.ne')
      have := hB _ ⟨by simp [norm_smul, x0.ne'], (cs _ t0 x hx).2⟩
      rw [(hY x hx).1 i _ t0, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ x0] at this
      nlinarith [le_abs_self B, abs_nonneg B]
    let U : Ideal (w341306.w704041 N) := ⟨⟨⟨{u | ∃ f, ∀ z ∈ v439092 G, eval z f = eval z u * Y i z}, fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun z hz => by
      rw [map_add, map_add, p z hz, q z hz, add_mul]⟩⟩, 0, fun z _ => by simp⟩, fun c u ⟨a, p⟩ => ⟨c * a, fun z hz => by
      rw [smul_eq_mul, map_mul, map_mul, p z hz, mul_assoc]⟩⟩
    obtain ⟨e, he⟩ : X l ∈ U.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro x hx
      by_contra h
      obtain ⟨u, f, p, q⟩ := this x ⟨fun e => h (by simp [e]), fun j => hx (G j) ⟨0, fun z hz => by rw [hz.2, map_zero, zero_mul]⟩⟩
      exact p (hx u ⟨f, q⟩)
    exact ⟨e, fun e' h => U.pow_mem_of_pow_mem he h⟩
  choose e he using ex
  obtain ⟨E, hE⟩ := (Set.finite_range fun p : Fin N × Fin N => e p.1 p.2).bddAbove
  choose f hf using fun i l => he i l E (hE ⟨(i, l), rfl⟩)
  have k : ∀ i l, ∀ z ∈ v439092 G, eval z (homogeneousComponent (E + 1) (f i l)) = z l ^ E * Y i z := fun i l z hz => w172155.v804236 fun t ht => by
    rw [hf i l _ (cs t ht z hz), (hY z hz).1 i t ht, map_pow, eval_X, Pi.smul_apply, smul_eq_mul]
    ring
  have r : ∀ p : w341306.w704041 N, (∀ z ∈ v439092 G, eval z p = 0) → v795985 (gen G) p := fun p h =>
    w293067 N c ℂ J G w942729 p ℂ (RingHom.id ℂ) fun x hx => h x ⟨hx.1, fun j => hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  refine ⟨E, fun i l => homogeneousComponent (E + 1) (f i l), fun i l => homogeneousComponent_isHomogeneous _ _, fun i l l' => r _ fun z hz => ?_, fun j l => r _ fun z hz => ?_⟩
  · simp only [map_sub, map_mul, map_pow, eval_X, k _ _ z hz]
    ring
  · simp only [map_sub, map_sum, map_mul, map_pow, eval_X, k _ _ z hz, ← (hY z hz).2 j, Finset.mul_sum, mul_left_comm, sub_self]

end w675311
