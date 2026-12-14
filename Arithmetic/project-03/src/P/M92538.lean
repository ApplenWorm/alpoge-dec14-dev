module
public import P.M23763
public import P.M24649

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w994203 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    w247581 (S + Pi.single k {l}) τ a z =
      w909634 (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, w909634 (S i) τ (a i) (z i) := by
  rw [w247581, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem w076461 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => w247581 S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * w247581 (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => w909634 (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => w411228 (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => w247581 S τ a (z + t • V)) h ?_
  simp only [w994203, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w906503 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => w247581 S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * w247581 (S + Pi.single k {j}) τ a z) 0 := by
  refine (w076461 S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem w726570 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    w030128 (z + t • fun k => c k • Pi.single j 1) β =
      w030128 z β + t • fun k => (∑ m, (w770130 k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (w770130 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (w770130 k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (w770130 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (w770130 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (w770130 k m : ℂ) * z m l +
        t * ((∑ m, (w770130 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem w911899 (i k : Fin 4) : w770130 k i = w770130 i k := by
  fin_cases i <;> fin_cases k <;> simp [w770130]

private theorem w798213 (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem w581146 (i k : Fin 4) :
    ∑ m, (w770130 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = w770130 i k := by
  simp_rw [mul_comm (w770130 k _ : ℂ)]
  rw [w798213, w911899]

theorem w948149 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    w247581 (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      w122150 a β * ∑ k, (w770130 i k : ℂ) *
        w247581 (Pi.single k {j}) τ (w682693 a α) (w030128 z β) := by
  have hL := w906503 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β *
      w247581 0 τ (w682693 a α) (w030128 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (w770130 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          w247581 (0 + Pi.single k {j}) τ (w682693 a α) (w030128 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [w726570]
    exact w906503 0 hτ _ _ _ j
  have e : (fun t : ℂ => w247581 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β *
        w247581 0 τ (w682693 a α) (w030128 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => w973765 hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [w798213, w581146, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w929626 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    w247581 (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      w122150 a β * ∑ k, ∑ k', (w770130 i k : ℂ) * (w770130 i' k' : ℂ) *
        w247581 (Pi.single k {j} + Pi.single k' {j'}) τ (w682693 a α) (w030128 z β) := by
  have hL := w906503 (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β *
      ∑ k, (w770130 i k : ℂ) * w247581 (Pi.single k {j}) τ (w682693 a α)
        (w030128 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β * ∑ k, (w770130 i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (w770130 k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          w247581 (Pi.single k {j} + Pi.single k' {j'}) τ (w682693 a α) (w030128 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [w726570]
    exact w906503 _ hτ _ _ _ j'
  have e : (fun t : ℂ => w247581 (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, w122150 a β *
        ∑ k, (w770130 i k : ℂ) * w247581 (Pi.single k {j}) τ (w682693 a α)
          (w030128 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => w948149 hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [w798213, w581146] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end w439130.w611278
