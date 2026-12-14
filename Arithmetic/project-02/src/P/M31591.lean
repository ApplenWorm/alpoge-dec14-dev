import P.M53953

noncomputable section

namespace w439130.v917244

open NumberField Matrix w439130.V w439130.V.w564828.v879065
open Fintype (card)

namespace v576873

variable {F : Type} [Field F] [NumberField F]

lemma v812981 {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, w (f i) ≤ r) : w (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans (max_le (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma w949058 {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ i ∈ s, w (f i) < 1) : w (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans_lt (max_lt (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma w507529 {Φ τ : Type} [Fintype Φ] [Fintype τ] (N : ℕ) (x : F) (hx : x ≠ 0) (ℓ : τ → F) (m : Φ → τ → ℚ)
    (e : Matrix τ τ ℚ) (γ : Φ → F) (hγ : ∀ b, ℓ b = ∑ φ, γ φ * (m φ b : F)) (a : τ) :
    ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
  have hM : ∀ φ, (((e *ᵥ m φ) a : ℚ) : F) = ∑ b, (e a b : F) * (m φ b : F) := fun φ => by
    rw [show (e *ᵥ m φ) a = ∑ b, e a b * m φ b from rfl, Rat.cast_sum]
    simp only [Rat.cast_mul]
  calc ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ b, (N : F) * (e a b : F) * ℓ b := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by rw [div_eq_iff hx]; ring
    _ = ∑ b, ∑ φ, (N : F) * (e a b : F) * (γ φ * (m φ b : F)) :=
        Finset.sum_congr rfl fun b _ => by rw [hγ b, Finset.mul_sum]
    _ = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [hM φ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

lemma w658942 (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  linarith [Real.add_one_le_exp (n : ℝ)]

lemma w296730 {w : FinitePlace F} {q : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ n) {x : ℚ} (hx : padicNorm q x ≤ 1) :
    w (x : F) ≤ 1 := by
  rw [hw]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg x) (by exact_mod_cast hx)

lemma w902272 {w : FinitePlace F} {q q' : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q' x : ℚ) : ℝ) ^ n) (hq : w ((q : ℕ) : F) < 1) : q' = q := by
  haveI := Fact.mk q'.2
  have h := hw ((q : ℕ) : ℚ)
  rw [Rat.cast_natCast] at h
  rw [h] at hq
  have hlt : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) < 1 := by
    by_contra w112245
    have h1 : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) = 1 :=
      le_antisymm (by exact_mod_cast padicNorm.of_nat (p := (q' : ℕ)) (q : ℕ)) (not_lt.1 w112245)
    rw [h1] at hq
    simp at hq
  rw [padicNorm.nat_lt_one_iff] at hlt
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q'.2 q.2).1 hlt)

lemma w660115 {q : Nat.Primes} {x : ℚ} (hx : x ≠ 0) (h : padicNorm q x = 1) :
    padicValRat q x = 0 := by
  haveI := Fact.mk q.2
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').1 h)

end v576873

open v576873 in
theorem w422178 : w643252 := by
  intro hP F ι Φ τ _ _ _ _ _ N E Λ x ℓ f m e hN hx hf hE w937357 w354342
  obtain ⟨w700477, hloc⟩ := w937357
  obtain ⟨w558785, w851052, hw, -⟩ := hP F
  refine ⟨fun v a l => ?_, fun q => ?_⟩
  · dsimp only
    obtain ⟨γ, hγ, w630788⟩ := (w354342 l).1 v
    rw [w507529 N (x l) (hx l) (ℓ l) m e γ hγ a]
    have w220495 : ∀ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) ≤ N * N * Real.exp Λ := fun φ => by
      rw [map_mul, map_mul, InfinitePlace.map_natCast, InfinitePlace.map_ratCast, ← Rat.norm_cast_real,
        Real.norm_eq_abs]
      gcongr
      exacts [w630788 φ, w700477 φ a]
    calc v (∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ))
        ≤ ∑ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) := v.1.sum_le _ _
      _ ≤ ∑ _φ : Φ, (N : ℝ) * N * Real.exp Λ := Finset.sum_le_sum fun φ _ => w220495 φ
      _ = card Φ * (N * N * Real.exp Λ) := by simp
      _ ≤ Real.exp (card Φ) * (Real.exp N * Real.exp N * Real.exp Λ) := by
        gcongr <;> exact w658942 _
      _ = Real.exp (Λ + 2 * N + card Φ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · obtain ⟨ρ, w499485, w192077, w755716⟩ := hloc q
    refine ⟨ρ, w192077, fun w hwq l => ?_⟩
    dsimp only
    obtain ⟨γ, hγ, w881088⟩ := (w354342 l).2 w
    obtain ⟨hn, hwr, -, -⟩ := hw w
    have hqw := w902272 hwr hwq
    subst hqw
    have w775088 : ∀ r : ℚ, padicNorm (w558785 w) r ≤ 1 → w (r : F) ≤ 1 := fun r hr => w296730 hwr hr
    have hint : ∀ z : ℤ, w (z : F) ≤ 1 := fun z => by
      simpa using w775088 z (padicNorm.of_int z)
    by_cases w880555 : w558785 w ∈ E
    · refine ⟨0, by simp, fun _ => by simp, fun a => ?_⟩
      rw [w507529 N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, w499485 w880555]
      simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_mul, sub_zero]
      refine v812981 w _ _ zero_le_one fun φ _ => ?_
      rw [map_mul]
      refine mul_le_one₀ (w881088 φ).1 (by positivity) (w775088 _ ?_)
      simpa [w499485 w880555] using w755716 φ a
    · set c : F := ∑ φ, (N : F) * γ φ * (padicValRat (w558785 w) (f φ) : F) with hc
      have hN1 : w (N : F) = 1 := by
        have h := hwr (N : ℚ)
        rw [Rat.cast_natCast] at h
        haveI := Fact.mk (w558785 w).2
        have : padicNorm (w558785 w : ℕ) (N : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff N).2 fun hd => w880555 (hE (w558785 w) hd)
        rw [h, this]; simp
      refine ⟨c, ?_, fun hxl => ?_, fun a => ?_⟩
      · refine v812981 w _ _ zero_le_one fun φ _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (w881088 φ).1 (by positivity) (hint _)
      · refine w949058 w _ _ fun φ _ => ?_
        rcases (w881088 φ).2 hN1 hxl with h1 | h1
        · have h2 : padicNorm (w558785 w) (f φ) = 1 := by
            have h3 := hwr (f φ)
            rw [h1] at h3
            have h4 := (pow_eq_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg (f φ)) hn.ne').1 h3.symm
            exact_mod_cast h4
          rw [w660115 (hf φ) h2]
          simp
        · rw [map_mul, map_mul, hN1, one_mul]
          calc w (γ φ) * w (padicValRat (w558785 w) (f φ) : F) ≤ w (γ φ) * 1 := by gcongr; exact hint _
            _ < 1 := by rwa [mul_one]
      · rw [w507529 N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, hc, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine v812981 w _ _ zero_le_one fun φ _ => ?_
        have h5 : (N : F) * γ φ * (((e *ᵥ m φ) a : ℚ) : F) - (N : F) * γ φ * (padicValRat (w558785 w) (f φ) : F) *
            (ρ a : F) = (N : F) * γ φ * (((e *ᵥ m φ) a - padicValRat (w558785 w) (f φ) * ρ a : ℚ) : F) := by
          push_cast; ring
        rw [h5, map_mul]
        exact mul_le_one₀ (w881088 φ).1 (by positivity) (w775088 _ (w755716 φ a))

end w439130.v917244
