import P.M62711
import P.M87293
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem w249175.P.w060384.v122109 (w553964 : w249175.w062234) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ w249175.Q) : ∃ C : ℝ, ∀ p : σ → w249175.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → w249175.ht p ≤ C + w249175.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + w249175.ht (w249175.v122109 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := w553964 σ ι (Option (σ × ι × D)) p (p ∘ u) (w249175.v122109 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact w249175.P.w060384.w596958 v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (w249175.v122109 (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem w249175.P.w573453 (hk : w249175.w678707) (w553964 : w249175.w062234) : w249175.w865545 := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := w249175.P.w060384.v537254 (K := w249175.Q) S hh h0
  obtain ⟨C1, h1⟩ := w249175.P.w060384.v122109 w553964 (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨w171972, h2⟩ := w249175.P.w060384.v122109 w553964 (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 w171972, fun a b s t hs hS => ?_⟩
  obtain ⟨l, w702372, a0, w277002, h⟩ := hG a b s t hs hS
  have a1 : w249175.ht (elim a (l • b)) ≤ C1 + w249175.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : w249175.ht (elim a (l • b)) ≤ w171972 + w249175.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero w702372 w277002) fun k c hc => (h k c hc).2
  have a3 : w249175.ht a ≤ w249175.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have w560602 : w249175.ht (l • b) ≤ w249175.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have w531508 : w249175.ht (l • b) = w249175.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, w702372, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 w171972, le_max_right C1 w171972]
