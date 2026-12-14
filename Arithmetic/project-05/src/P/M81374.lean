module
public import P.M32997
public import P.M49548
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065
open NumberField Module Matrix w439130.V.w618655 w439130.V.w564828.v879065 w439130.V.w564828.v879065.w452515

namespace w394232

theorem v159485 {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.v435866 hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.v904578 (h.v707039 hM h1) (h.up hN' (by norm_num))
  have w563608 : n * ((M + 1) * N) ≤ G^[3] b := h.v904578 (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.v904578 hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.v707039 hfac w563608
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.v707039 h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have w079641 : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have w166225 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left w079641 w143865, mul_le_mul_of_nonneg_left w166225 w143865]

open w452515 Classical in
theorem w328724 (w683356 : w735649) (rankOne : w623690) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (w177479 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (w530810 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (w937357 : w545283 E Λ f m)
    (w354342 : ∀ β k, w011663 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    w439130.V.w449595 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨w558785, w784294, hw, hD⟩ := w683356 F
  obtain ⟨w107818, w216390⟩ := w937357
  simp only [w011663] at w354342
  have w557112 : ∀ β, (ℓ β).det = c * j β := fun β => ((w177479 β).2.2).symm
  have w090100 : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [w557112]
    exact mul_ne_zero hc (w177479 β).1
  have w595136 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport w595136)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (w177479 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((w177479 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold w439130.V.w449595
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra w945463
    obtain ⟨_, _, hj⟩ := hout w w945463
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := w266534 n N M hΦ v (ℓ (a v)) m Λ w107818 fun k => (w354342 (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (w090100 _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have w573381 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [w557112, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (w177479 _).1).ne']
      ring
    rw [w573381]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨w022898, w107972, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, w499485, hρ, hm⟩ := w216390 (w558785 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [w557112, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (w177479 _).1).ne']
      ring
    have w226332 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu w880555 w880555
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) _ w226332 fun _ => rfl
      linarith [key.1 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) _ w226332 fun _ => rfl
      linarith [key.2 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 w880555]
  · set S := hfin.toFinset
    have hpc := w111065 c hc S fun w hw => (hout w hw).1
    have w237598 := w111065 (N : F) w595136 S fun w hw => (hout w hw).2.1
    have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at w237598
    rw [← Finset.sum_mul, w098827] at w237598
    have hD' := hD (S.filter fun w => w558785 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end w394232

open w394232 in
theorem w879413 : w668433 := by
  intro w683356 rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc w177479 hf w530810 w937357 w354342 a b
  refine (w328724 w683356 rankOne n N j u ℓ c f m E Λ hN hc w177479 hf w530810 w937357 w354342 a b).trans ?_
  have hC := v159485 hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end w439130.V.w214750.v879065
