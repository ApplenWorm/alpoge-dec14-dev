import P.M51124

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

namespace w118186

theorem w291279 (a b : ℤ) : v023688 (a * b) ≤ v023688 a + v023688 b := by
  unfold v023688
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem w729829 {α : Type} (t : Finset α) (x : α → ℤ) : v023688 (∏ i ∈ t, x i) ≤ ∑ i ∈ t, v023688 (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [v023688]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w291279 _ _).trans (by linarith)

theorem w579234 {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    w110935 w U ≤ U.totalDegree * B := by
  unfold w110935
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem w333439 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [w582906]

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159
  rw [Nat.ceil_le, w333439]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem w013660 (k : ℕ) (hk : 1 ≤ k) : 0 < w455204 k ∧ w455204 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w911673 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold w455204
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem w557314 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (w582906 n k : ℝ) ∧ 1 / (w582906 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w376869 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [w333439]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) w376869⟩

theorem w867830 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ w029735 n k := by
  have := w013660 k hk
  have := w557314 n k hk
  unfold w029735
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem w585878 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w156710 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have w068509 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have w595136 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold w029735 w455204 w885182
    rw [w333439]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end w118186

open w118186 in
theorem w664007 : w118186 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs w993658 J z ρ u g τ γ M w513829 hC hM w138088
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have w890153 : (w885182 k : ℝ) = 4 * k := by simp [w885182]
  have w121855 : (w093005 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w093005]
  have w404670 := w867830 n k hk
  have hT := w585878 n k hk hnk
  obtain ⟨he0, he1⟩ := w013660 k hk
  obtain ⟨hr0, hr1⟩ := w557314 n k hk
  have w560937 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ w232697 (s := s) n k τ u l ∧ w232697 (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (w927159 n k τ l : ℝ) * w029735 n k ∧ (w927159 n k τ l : ℝ) * w029735 n k ≤ 1 / 4
      have w528198 : (w927159 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast w002612 n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) w404670, ?_⟩
      calc (w927159 n k τ l : ℝ) * w029735 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k :=
            mul_le_mul_of_nonneg_right w528198 w404670
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ w029735 n k ∧ w029735 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 w404670
      exact ⟨w404670, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (w885182 k : ℝ)) ∧ 1 / (4 * (w885182 k : ℝ)) ≤ 1 / 4
        rw [w890153]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (w110935 (w927159 n k τ) (u j f) : ℝ) * w029735 n k ∧ (w110935 (w927159 n k τ) (u j f) : ℝ) * w029735 n k ≤ 1 / 4
        have w041411 : (w110935 (w927159 n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := w579234 (w927159 n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => w002612 n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) w404670, ?_⟩
        calc (w110935 (w927159 n k τ) (u j f) : ℝ) * w029735 n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * w029735 n k :=
              mul_le_mul_of_nonneg_right w041411 w404670
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + w455204 k) / (w885182 k : ℝ) ∧ (1 / 4 + w455204 k) / (w885182 k : ℝ) ≤ 1 / 4
        rw [w890153]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (w582906 n k : ℝ) + 2 * w455204 k) / (w885182 k : ℝ) ∧
          (1 / (w582906 n k : ℝ) + 2 * w455204 k) / (w885182 k : ℝ) ≤ 1 / 4
        rw [w890153]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have w618899 : ∀ j < s, (∀ f, g j f ≤ w093005 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      v023688 (eval z (u j f)) ≤ (w885182 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ w451514 k γ j ∧
      w451514 k γ j + 1 / (w093005 k : ℝ) ≤ ∑ f, g j f * (v023688 (eval z (u j f)) / (w885182 k * J)) := by
    intro j hj
    obtain ⟨hf, w683248, w528902, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, w683248, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold w093005
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [w890153]
      have := mul_le_mul_of_nonneg_right hK w513829.le
      linarith [(hf f).2.2.2]
    · unfold w451514
      rw [w890153]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (v023688 (eval z (u j f)) / (w885182 k * J)) =
          (∑ f, (g j f : ℝ) * (v023688 (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [w890153]
        ring
      rw [hsum]
      unfold w451514
      rw [w890153, w121855]
      have w740289 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, w618899, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have w728137 : v023688 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, v023688 (eval z (u j f)) :=
      (w729829 _ _).trans (Finset.sum_le_sum fun j _ => w729829 _ _)
    have w325597 : ∑ j : Fin s, ∑ f, v023688 (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have w725415 : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have w285175 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have w986159 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have w297941 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have w963968 : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK w285175 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right w986159 w513829.le
    have hB := mul_le_mul_of_nonneg_right w963968 (by linarith : (0 : ℝ) ≤ J / 4)
    have w819175 : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) w513829.le
    have w432594 := w291279 M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [w121855, w890153]
    nlinarith

end w439130.E.w735106
