import P.M21856

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Filter Topology NumberField Height

theorem w758821 {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) (c : ℕ → K) :
    logHeight₁ (∑ k ∈ Finset.range (n + 1), c k * x ^ k) ≤
      n * (Module.finrank ℚ K * Real.log 2 + logHeight₁ x) + ∑ k ∈ Finset.range (n + 1), logHeight₁ (c k) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero, mul_one]
    have h1 := logHeight₁_add_le ((∑ k ∈ Finset.range (n + 1), c (k + 1) * x ^ k) * x) (c 0)
    have h2 := logHeight₁_mul_le (∑ k ∈ Finset.range (n + 1), c (k + 1) * x ^ k) x
    have h3 := ih fun k => c (k + 1)
    rw [totalWeight_eq_finrank] at h1
    push_cast
    linarith

theorem w525377 {K : Type} [Field K] [NumberField K] {x : K} {n : ℕ} {c : ℕ → K}
    (h : ∑ k ∈ Finset.range (n + 1), c k * x ^ k + x ^ (n + 1) = 0) :
    logHeight₁ x ≤ n * Real.log 2 * Module.finrank ℚ K + ∑ k ∈ Finset.range (n + 1), logHeight₁ (c k) := by
  have := w758821 x n c
  rw [eq_neg_of_add_eq_zero_left h, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this
  linarith

variable (S : w334845)

theorem v778051 (m : ℕ) : (1 : ℝ) ≤ Module.finrank ℚ (S.k m) := by
  have := S.w086941 m
  exact_mod_cast Module.finrank_pos

theorem w846707 (x : ∀ m, S.k m) (m : ℕ) : 0 ≤ S.ht x m :=
  haveI := S.w086941 m
  div_nonneg (div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (S.pos m).le

theorem small (c : ℝ) : Tendsto (fun m => c / S.h m) S.𝒰 (𝓝 0) := by
  have : Tendsto (fun m => 1 / S.h m) S.𝒰 (𝓝 0) := squeeze_zero (fun m => (one_div_pos.2 (S.pos m)).le) (fun m => by
    have := S.w086941 m
    have h1 : 0 ≤ w909225 (S.k m) := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero _)))
      (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith [v778051 S m]) (S.pos m).le) S.w641148
  simpa [div_eq_mul_inv] using this.const_mul c

theorem w161048 {x : ∀ m, S.k m} {ι : Type} (s : Finset ι) (y : ι → ∀ m, S.k m) (c : ℝ) (m : ℕ)
    (h : haveI := S.w086941 m; logHeight₁ (x m) ≤ c * Module.finrank ℚ (S.k m) + ∑ i ∈ s, logHeight₁ (y i m)) :
    S.ht x m ≤ c / S.h m + ∑ i ∈ s, S.ht (y i) m := by
  have d : (0 : ℝ) < Module.finrank ℚ (S.k m) := one_pos.trans_le (v778051 S m)
  simp only [w334845.ht, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right h d.le).trans_eq ?_) (S.pos m).le
  rw [add_div, mul_div_cancel_right₀ _ d.ne']

def w397363 (P : (ℕ → ℝ) → Prop)
    (h : ∀ (f g g' : ℕ → ℝ) (c : ℝ), (∀ m, 0 ≤ f m) → (∀ m, f m ≤ c / S.h m + (g m + g' m)) → P g → P g' → P f)
    (h0 : P 0) : Subfield S.G where
  carrier := {a | ∃ x, a = S.w656176 x ∧ P (S.ht x)}
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x * y, rfl, h _ _ _ 0 (w846707 S _) (fun m => by
      have := S.w086941 m
      simpa using w161048 S Finset.univ ![x, y] 0 m (by simpa using logHeight₁_mul_le (x m) (y m))) hx hy⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x + y, rfl, h _ _ _ (Real.log 2) (w846707 S _) (fun m => by
      have := S.w086941 m
      simpa using w161048 S Finset.univ ![x, y] (Real.log 2) m (by
        simpa [totalWeight_eq_finrank, mul_comm, add_assoc] using logHeight₁_add_le (x m) (y m))) hx hy⟩
  one_mem' := ⟨1, rfl, by rwa [show S.ht 1 = 0 from funext fun m => by simp [w334845.ht]]⟩
  zero_mem' := ⟨0, rfl, by rwa [show S.ht 0 = 0 from funext fun m => by simp [w334845.ht]]⟩
  neg_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨-x, rfl, by rwa [show S.ht (-x) = S.ht x from funext fun m => by simp [w334845.ht, logHeight₁_neg]]⟩
  inv_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨x⁻¹, rfl, by rwa [show S.ht x⁻¹ = S.ht x from funext fun m => by simp [w334845.ht, logHeight₁_inv]]⟩

theorem w787063 : w383021 := by
  intro S
  let k₀ := w397363 S (fun f => Tendsto f S.𝒰 (𝓝 0)) (fun f g g' c h0 h1 a b =>
    squeeze_zero h0 h1 (by simpa using (small S c).add (a.add b))) tendsto_const_nhds
  refine ⟨k₀, w397363 S (fun f => ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), f m ≤ C) (fun f g g' c _ h1 ⟨C, a⟩ ⟨C', b⟩ => ⟨1 + (C + C'), by
      filter_upwards [a, b, (small S c).eventually (eventually_le_nhds one_pos)] with m a b d
      linarith [h1 m]⟩) ⟨0, .of_forall fun _ => le_rfl⟩, rfl,
    Set.ext fun a => ⟨fun ⟨x, e, C, h⟩ => ⟨x, C, e, h⟩, fun ⟨x, C, e, h⟩ => ⟨x, e, C, h⟩⟩,
    fun a ⟨x, e, h⟩ => ⟨x, e, 1, Tendsto.eventually h (eventually_le_nhds one_pos)⟩, fun x hx => ⟨x, rfl, ?_⟩⟩
  obtain ⟨p, hp, e⟩ := hx.isIntegral
  choose c c1 c2 using fun k => (p.coeff k).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at e
  generalize p.natDegree = n at e
  cases n with
  | zero => simp at e
  | succ n =>
    have e' : Germ.coeRingHom (S.𝒰 : Filter ℕ) (∑ k ∈ Finset.range (n + 1), (fun m => (c k m : ℂ)) *
        (fun m => (x m : ℂ)) ^ k + (fun m => (x m : ℂ)) ^ (n + 1)) = Germ.coeRingHom _ 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, map_zero]
      refine Eq.trans ?_ e
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (c1 k).symm
    refine squeeze_zero' (.of_forall (w846707 S x)) ((Germ.coe_eq.1 e').mono fun m hm => w161048 S (Finset.range (n + 1)) c
      (n * Real.log 2) m ?_) (by simpa using (small S _).add (tendsto_finsetSum _ fun k _ => c2 k))
    have := S.w086941 m
    exact w525377 (Subtype.ext (by simpa using hm))

end w228282.w642562.K
