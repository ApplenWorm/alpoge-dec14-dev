import P.M99403
set_option autoImplicit false

open MvPolynomial Filter
namespace w341306.w618655.w998768
variable {σ L : Type} [Field L] [CharZero L] (x : σ → L)
theorem den (P : MvPolynomial σ ℚ) : ∃ N > (0 : ℕ), ∃ P' : MvPolynomial σ ℤ, N * aeval x P = aeval x P' := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.den_pos, C a.num, by rw [aeval_C, aeval_C, eq_ratCast, eq_intCast, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]⟩
  | add p q hp hq =>
    obtain ⟨N, n, P, e⟩ := hp
    obtain ⟨N', n', P', e'⟩ := hq
    exact ⟨N * N', mul_pos n n', N' * P + N * P', by simp only [map_add, map_mul, map_natCast, ← e, ← e', Nat.cast_mul]; ring⟩
  | mul_X p i hp =>
    obtain ⟨N, n, P, e⟩ := hp
    exact ⟨N, n, P * X i, by rw [map_mul, map_mul, aeval_X, aeval_X, ← e, mul_assoc]⟩
theorem v867707 {c : ℕ} (e : Fin c → σ) (H : ∀ O : ValuationSubring L, (∀ a : ℚ, algebraMap ℚ L a ∈ O) → (∀ s, x s ∈ O) → ∃ j, 1 ≤ O.valuation (x (e j))) :
    ∃ N > (0 : ℕ), ∃ P : Fin c → MvPolynomial σ ℤ, (N : L) = ∑ j, x (e j) * aeval x (P j) := by
  have t : (Ideal.span (Set.range fun j => ⟨x (e j), X (e j), aeval_X x _⟩) : Ideal (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] L).range.toSubring) = ⊤ := by_contra fun n => by
    obtain ⟨O, l, s⟩ := Ideal.image_subset_nonunits_valuationSubring _ n
    obtain ⟨j, hj⟩ := H O (fun a => l ⟨C a, aeval_C x a⟩) fun s => l ⟨X s, aeval_X x s⟩
    exact hj.not_gt (O.mem_nonunits_iff.1 (s ⟨_, Ideal.subset_span ⟨j, rfl⟩, rfl⟩))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 t)
  choose R hR using fun j => (a j).2
  choose N n P p using fun j => den x (R j)
  choose M hM using fun j => Finset.dvd_prod_of_mem N (Finset.mem_univ j)
  refine ⟨∏ j, N j, Finset.prod_pos fun j _ => n j, fun j => M j * P j, ?_⟩
  have := congrArg (Subring.subtype _) ha
  rw [map_sum, map_one] at this
  rw [← mul_one ((∏ j, N j : ℕ) : L), ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM j, map_mul (aeval x), map_natCast, ← p, show aeval x (R j) = (a j).1 from hR j, Nat.cast_mul]
  show _ * ((a j).1 * x (e j)) = _
  ring
end w341306.w618655.w998768

theorem w341306.w618655.w624512 : w341306.w618655.w903617 → w341306.w618655.w898485 := by
  intro wd ι κ L _ _ _ _ c y h h' H
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n, P, e⟩ := w341306.w618655.w998768.v867707 (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (fun j => .inr (.inl j)) fun O o m =>
    (H O o fun i => m (.inl i)).imp fun j u => u (k j) (m (.inr (.inr j)))
  filter_upwards [eventually_ge_atTop N, eventually_all.2 fun j => (wd _ (P j) 0).2.1] with b l w
  exact ⟨N, l, n, _, fun j => ⟨P j, w j, rfl⟩, e⟩
