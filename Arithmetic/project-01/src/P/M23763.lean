module
public import P.M13176
public import P.M50379

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w152715 {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, w560398⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 w560398]
      exact (summable_mul_of_summable_norm h0 w560398).hasSum
    have hs := Summable.mul_norm h0 w560398
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have w728137 : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have w990265 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext w728137
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (w728137 p)
    exact ⟨e.hasSum_iff.mp (w990265 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem w863882 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, w745677 τ (z i) fun j => n i j + a i j)
      (w247581 0 τ a z) := by
  have h := (w152715 4 (fun i (n : Fin g → ℤ) => w745677 τ (z i) fun j => n j + a i j)
    fun i => (w153136 0 hτ (a i) (z i)).congr fun n => by simp [w223043]).1
  convert h using 1
  simp only [w247581, w909634, w223043, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem w096921 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, w770130 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, w770130 i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, w770130]
  ring

private theorem w675796 (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, w770130 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (w770130 i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, w770130]
  ring

private theorem w303609 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, w745677 τ (fun j => ∑ k, (w770130 i k : ℂ) * w k j)
        (fun j => ∑ k, w770130 i k * v k j) =
      ∏ i, w745677 τ (w i) (v i) := by
  simp only [w745677, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w096921,
    w675796]

private theorem w734248 (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    w745677 τ (z + c) u =
      w745677 τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [w745677, w745677, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem w448485 (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    w122150 a β *
        ∏ i, w745677 τ (w030128 z β i) (fun j => (m i j : ℝ) + w682693 a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, w745677 τ (fun j => ∑ k, (w770130 i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, w770130 i k * a k j)) := by
  have w379370 : ∀ i, w030128 z β i =
      (fun j => ∑ k, (w770130 i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + w682693 a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, w770130 i k * a k j :=
    fun i => funext fun j => by rw [w682693]; ring
  simp only [w379370, hshift, w734248, Finset.prod_mul_distrib, ← Complex.exp_sum,
    w122150]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have w997474 : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [w997474]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [w770130]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w973765 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    w247581 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      w122150 a β * w247581 0 τ (w682693 a α) (w030128 z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, w745677 τ (fun j => ∑ k, (w770130 i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, w770130 i k * a k j) := fun α =>
    (w863882 hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, w770130 i k * a k j)
      fun i j => ∑ k, (w770130 i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := w425424 (fun x => ∏ i, w745677 τ (fun j => ∑ k, (w770130 i k : ℂ) * z k j)
    fun j => x i j + ∑ k, w770130 i k * a k j) hF
  beta_reduce at key
  rw [← (w863882 hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, w745677 τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, w745677 τ (fun j => ∑ k, (w770130 i k : ℂ) * z k j)
          (fun j => ∑ k, w770130 i k * (n k j : ℝ) + ∑ k, w770130 i k * a k j) :=
        tsum_congr fun n =>
          (w303609 τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (w863882 hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (w448485 τ a z α β m).symm

end w439130.w611278
