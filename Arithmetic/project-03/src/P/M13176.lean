module
public import P.M50917

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private def w582099 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma w344973 (i k : Fin 4) :
    w770130 i k = (w582099 i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [w770130, w582099]

private lemma w665075 (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, w770130 i k * (v k : ℝ) = ((∑ k, w582099 i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w344973]
  ring

private def w288632 (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma w263433 (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((w288632 n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def w812373 : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def w839650 (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, w582099 i k * n k j - (∑ k, n k j) % 2) / 2

private def w682921 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, w582099 k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma w418164 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, w582099 i k * w682921 α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [w682921, w582099, Fin.sum_univ_four] <;> omega

private lemma w581778 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : w288632 (w682921 α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, w682921 α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [w682921, w582099, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, w682921 α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma w728013 (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * w839650 n i j + (∑ k, n k j) % 2 = ∑ k, w582099 i k * n k j := by
  fin_cases i <;> simp [w839650, w582099, Fin.sum_univ_four] <;> omega

private lemma w568574 (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, w839650 n i j) := by
  rw [Int.even_iff]
  simp [w839650, w582099, Fin.sum_univ_four]
  omega

private lemma w791940 (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, w582099 i k * n k j = ∑ k, w582099 i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [w582099, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma w896037 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, w770130 i k * (w682921 α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := w665075 (fun k => w682921 α m k j) i
  rw [h, w418164 α m hm]
  push_cast
  ring

private lemma w546310 (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, w770130 i k * (n k j : ℝ) =
      (w839650 n i j : ℝ) + ((w288632 n j : ℕ) : ℝ) / 2 := by
  have h := w665075 (fun k => n k j) i
  rw [h, ← w728013 n i j,
    show ((w288632 n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← w263433]; norm_cast]
  push_cast
  ring

private lemma w302310 (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, w770130 i k * (n k j : ℝ) = ∑ k, w770130 i k * (n' k j : ℝ)) :
    n = n' := by
  refine w791940 n n' fun i j => ?_
  have e := h i j
  have hn := w665075 (fun k => n k j) i
  have hn' := w665075 (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma w044803 (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have w728137 := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at w728137
  simp_rw [hsplit]
  rw [← w728137]
  have w220495 : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [w220495]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma w405290 (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, w812373.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, w044803 (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [w812373, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma w556977 (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if w288632 n = α then
        F (fun i j => ∑ k, w770130 i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, w812373.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator w812373).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : w812373 => w682921 α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := w896037 α m.1 m.2 i j
    rw [show w682921 α m.1 = w682921 α m'.1 from h,
      w896037 α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨w839650 n, w568574 n⟩, ?_⟩
    refine w302310 _ _ fun i j => ?_
    rw [w896037 _ _ (w568574 n), w546310]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [w581778 α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact w896037 α m.1 m.2 i j

theorem w425424 (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, w770130 i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => w556977 F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (w405290 F α (hF α)).symm

end w439130.w611278
