import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.B.w269864
open MvPolynomial
variable {k L ι κ σ : Type} [Field k] [Field L] [Algebra k L]

theorem v791575 [Fintype κ] (y : ι → L) (w : κ → L)
    (H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ i, y i ∈ O) → ∃ j, 1 ≤ O.valuation (w j)) :
    ∃ a : κ → MvPolynomial (ι ⊕ κ) k, aeval (Sum.elim y w) (∑ j, a j * X (.inr j) - 1) = 0 := by
  generalize hA : (aeval (Sum.elim y w) : MvPolynomial (ι ⊕ κ) k →ₐ[k] L).range = A
  have hs : ∀ v, Sum.elim y w v ∈ A := fun v => hA.le ⟨X v, aeval_X _ v⟩
  let z : κ → A.toSubring := fun j => ⟨w j, hs (.inr j)⟩
  have : Ideal.span (Set.range z) = ⊤ := by
    by_contra hI
    obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨j, hj⟩ := H O (fun c => h1 (A.algebraMap_mem c)) fun i => h1 (hs (.inl i))
    exact not_lt.2 hj (O.mem_nonunits_iff.1 (h2 ⟨z j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 this)
  choose p hp using fun j => (AlgHom.mem_range _).1 (hA.ge (a j).2)
  refine ⟨p, ?_⟩
  have := congrArg A.toSubring.subtype ha
  rw [map_sum, map_one] at this
  simp only [map_sub, map_sum, map_mul, aeval_X, map_one, hp]
  exact sub_eq_zero.2 this

variable [Algebra k ℂ]

theorem clear (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (f : C) (x : σ → L) (z : σ → ℂ) (h : ∀ i, ∃ c : C, (c : L) = f * x i ∧ φ c = φ f * z i)
    (P : MvPolynomial σ k) : ∃ (m : ℕ) (c : C), (c : L) = f ^ m * aeval x P ∧ φ c = φ f ^ m * aeval z P := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0, algebraMap k C r, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, c, a, b⟩ := hp
    obtain ⟨m', c', a', b'⟩ := hq
    refine ⟨m + m', f ^ m' * c + f ^ m * c', ?_, ?_⟩
    · push_cast
      rw [a, a', map_add]
      ring
    · simp only [map_add, map_mul, map_pow, b, b']
      ring
  | mul_X p i hp =>
    obtain ⟨m, c, a, b⟩ := hp
    obtain ⟨c', a', b'⟩ := h i
    refine ⟨m + 1, c * c', ?_, ?_⟩
    · push_cast
      rw [a, a', map_mul, aeval_X]
      ring
    · simp only [map_mul, aeval_X, b, b']
      ring

theorem w236842 (P : MvPolynomial σ k) : ∃ (B : ℝ) (c : ℕ), 0 ≤ B ∧ ∀ (z : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖z i‖ ≤ R) → ‖aeval z P‖ ≤ B * R ^ c := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨‖algebraMap k ℂ r‖, 0, norm_nonneg _, fun z R _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨B, c, a, b⟩ := hp
    obtain ⟨B', c', a', b'⟩ := hq
    refine ⟨B + B', c + c', add_nonneg a a', fun z R r h => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((b z R r h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r (Nat.le_add_right _ _)) a))
      ((b' z R r h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r (Nat.le_add_left _ _)) a')))
  | mul_X p i hp =>
    obtain ⟨B, c, a, b⟩ := hp
    refine ⟨B, c + 1, a, fun z R r h => ?_⟩
    rw [map_mul, aeval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (b z R r h) (h i) (norm_nonneg _) (by positivity)

theorem v044035 [Finite κ] (y : ι → L) (f : L) (g : κ → L)
    (H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) :
    ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
      (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
        ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖ := by
  have := Fintype.ofFinite κ
  obtain ⟨j₀, -⟩ := H ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have : Nonempty κ := ⟨j₀⟩
  by_cases w085608 : f = 0
  · refine ⟨0, 0, fun C φ y' f' g' R _ e _ _ _ => ⟨j₀, ?_⟩⟩
    rw [show f' = 0 from Subtype.ext (e.trans w085608)]
    simp
  obtain ⟨a, ha⟩ := v791575 (k := k) y (fun j => g j / f) fun O p q => (H O p q).imp fun j e => by
    rwa [map_div₀, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 w085608))]
  choose B c w858269 hB using fun j => w236842 (a j)
  have S0 : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => w858269 j
  refine ⟨∑ j, B j + 1, ∑ j, c j, ?_⟩
  rintro C φ y' f' g' R e1 rfl e2 r hy
  have w575353 : 1 ≤ R ^ ∑ j, c j := one_le_pow₀ r
  by_cases z : φ f' = 0
  · exact ⟨j₀, by rw [z, norm_zero]; positivity⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖φ (g' j) / φ f'‖
  have key : 1 ≤ (∑ j, B j + 1) * R ^ (∑ j, c j) * ‖φ (g' j) / φ f'‖ := by
    rcases le_total 1 ‖φ (g' j) / φ f'‖ with l | l
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) w575353) l
    obtain ⟨m, t, t1, t2⟩ := clear C φ f' (Sum.elim y fun j => g j / f') (Sum.elim (fun i => φ (y' i)) fun j => φ (g' j) / φ f') (by
      rintro (i | j)
      · exact ⟨f' * y' i, congrArg ((f' : L) * ·) (e1 i), map_mul _ _ _⟩
      · exact ⟨g' j, (e2 j).trans (mul_div_cancel₀ _ w085608).symm, (mul_div_cancel₀ _ z).symm⟩) (∑ j, a j * X (.inr j) - 1)
    rw [ha, mul_zero] at t1
    rw [show t = 0 from Subtype.ext t1, map_zero] at t2
    have w823203 := (mul_eq_zero.1 t2.symm).resolve_left (pow_ne_zero _ z)
    rw [map_sub, map_one, sub_eq_zero, map_sum] at w823203
    have w748634 : (1 : ℝ) ≤ ∑ i, B i * (R ^ (∑ j, c j) * ‖φ (g' j) / φ f'‖) := by
      rw [← norm_one (α := ℂ), ← w823203]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [map_mul, aeval_X, norm_mul, ← mul_assoc]
      refine mul_le_mul ((hB i _ R r ?_).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (w858269 i))) (hj i) (norm_nonneg _) (mul_nonneg (w858269 i) (by positivity))
      rintro (l' | l')
      exacts [hy l', (hj l').trans (l.trans r)]
    rw [← Finset.sum_mul] at w748634
    rw [mul_assoc]
    exact w748634.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨j, ?_⟩
  rwa [norm_div, ← mul_div_assoc, one_le_div₀ (norm_pos_iff.2 z)] at key
end w675311.B.w269864
