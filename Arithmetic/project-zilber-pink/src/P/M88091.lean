import P.M08156
import P.M39543

set_option autoImplicit false
namespace w399838.K.w669762
open Module IntermediateField

theorem w131401 (w085240 : w061500) {R : ℕ} (w641148 : 4 ≤ R) : ∃ c, v080436 R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → w357067 k η x → w816339 ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      w357067 k' (c' * (η + 1)) z := by
  obtain ⟨-, d, w086941, -⟩ := v537254 w085240 w641148 (w230733 R).toFinset fun z => (w230733 R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, v080436 R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, w123946 R z → z ∈ K :=
    ⟨_, d, w086941.to_finiteDimensional, fun z a => subset_adjoin _ _ ((w230733 R).mem_toFinset.2 a)⟩
  have r : v080436 R 0 R := ⟨w641148, le_rfl⟩
  have t : v080436 R 0 2 := r.v376620 (by omega)
  have o := r.add (t.v376620 one_le_two)
  have w966260 : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.v236714.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, w512593, s, s0, hs⟩ w022064 c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp w512593)
  obtain ⟨k', a, b, g, s', s1, w⟩ := v852754 (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 w966260) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := w022064 (j, ())
      obtain ⟨Q, w087246, w105579, w358612⟩ := w317477 (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (w085240 R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (w085240 R _ ((w085240 R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ w027524.mono (hs none) le_sup_left le_rfl) fun i => w027524.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((w358612 u).symm.trans (by rw [y, Polynomial.eval_zero])), w087246, fun i => (w105579 i).mono le_rfl ?_, (w358612 _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((v928440 (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) w512593)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem w149813 (w085240 : w061500) : w064731 := fun σ τ _ _ R x z k η w641148 n n' h r =>
  have w641148 : 65536 ≤ R := w641148
  (w131401 w085240 (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end w399838.K.w669762
