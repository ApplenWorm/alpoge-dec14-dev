import P.M97086

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130 MvPolynomial w403862 w560503.w403862

theorem w779547 : w033078 := by
  intro w151872 cN w593578 w926984 w674138 w254772 w945971 w226760 w055025 N q d t u hN F _ _ hd B w557112 T w254510 w461042 y hli c a
      J hc1 w009678
    w908846 w944431 w852349 w472461 hinf hfin hvol w513829 w251034 ξ hξ w786090 w336783
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (w038468 B)
  have w420040 : 1 ≤ w758976 B := by unfold w758976; linarith
  have w226872 : Real.log (w715702 B) ≤ w758976 B - 1 := by unfold w758976; linarith
  have hY : w151872 N q d t u + cN N q d t u + w593578 N q d t u + 1 ≤ w750042 w151872 cN w593578 N q d t u := by
    unfold w750042; exact Nat.le_mul_of_pos_left _ (by positivity)
  have w588374 : 4 ≤ w750042 w151872 cN w593578 N q d t u := by
    unfold w750042
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ w750042 w151872 cN w593578 N q d t u → (k : ℝ) * w758976 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) w513829
  have w984489 : 4 ≤ J := by
    have w251704 : (4 : ℝ) ≤ w750042 w151872 cN w593578 N q d t u := by exact_mod_cast w588374
    nlinarith
  have w632629 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := w926984 N q d t u hN F hd B w557112 w254510 y hli c J hc1 w009678 hinf
      (hcF _ (by omega))
  obtain ⟨w916375, y', A, M, hF⟩ :=
    w674138 N q d t u hN F hd B w557112 T w461042 y hli a J w908846 w944431 w852349 w472461 hfin hI.w467727
        (hcF _ (by omega)) w251034
  obtain ⟨j₁, j₂, w403562, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    w254772 N q d t u hN F hd B y hli J hI.w467727 (hcF _ (by omega)) ξ hξ w786090 w336783
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w532320 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have w232958 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos w532320.le hneg.le
    linarith [hP.h_pos]
  have w133564 : w439130.v023688 M ≤ J := hF.w721049.trans (hcF _ (by omega))
  have w860387 : w439130.v023688 M₀ ≤ J := hP.w048669.trans (hcF _ (by omega))
  have hsize := w531669 hN w110546 w632629 hI hF hP
  refine ⟨w265433 (t := t) B (w266604 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀,
      w266604 num w254510, M, M₀, w403562, j₁, j₂,
    w920990 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      w246440 := w289725 num hc1 w009678
      hb := w232958
      w837950 := hP.w837950
      w833129 := hP.w833129
      w031609 := ?_
      ne := ?_
      small := ?_ }
  · exact w738037 (t := t) B (w266604 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ M M₀ w403562
        j₁ j₂ hF.w624367 hF.w207501
      hP.w839619 hP.w793289 hP.w388209
  · intro x m
    refine w212577 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (w526282 _ m).trans ((w363740 hN B
        (w266604 num w254510) M M₀ w403562 hP.w837950 j₁ j₂ x).trans
      ((w088563 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (w507267 w151872 cN w593578 (by omega) w420040 w226872 hF.w721049 hP.w048669))))
  · exact w116703 hN w110546 (w289725 num hc1 w009678) w232958 hP.h_le
  · have w942730 : ∀ n : ℕ, n ≤ w040448 N q d t u → (n : ℝ) * J ≤ w040448 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w632629
    obtain ⟨hNB, -, w600512, -, -, hwB, w754179⟩ := w326244 N q d t u
    have w959680 : d * w993189 N q d t ≤ w040448 N q d t u := by
      have := w237624 N q d t u
      have h2 : d * w993189 N q d t ≤ w044854 N q d t u * w044854 N q d t u := Nat.mul_le_mul w600512 hwB
      have h3 : w044854 N q d t u * w044854 N q d t u ≤ w044854 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have w490760 : 2 * d * N ≤ w040448 N q d t u := by
      have := w237624 N q d t u
      have h2 : d * N ≤ w044854 N q d t u * w044854 N q d t u := Nat.mul_le_mul w600512 hNB
      have h3 : w044854 N q d t u * w044854 N q d t u ≤ w044854 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : w265433 (t := t) B (w266604 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ (w359502 0) =
          (∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t := rfl
      rw [hz]
      have hφ : v896959.w168457 ((∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t) ≤
          (w993189 N q d t : ℝ) * J :=
        hsize (w295913.v054334)
      have w774950 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.w500788
      have hu0 : ∀ g, Algebra.norm ℤ (w916375 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.w004220 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (w916375 g) : ℤ) : ℝ) ^ w988487 N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) : ℝ)| +
          ∑ g, (w988487 N q t : ℝ) * Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| ≤
          w439130.v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t)) := by
        refine le_trans (le_of_eq ?_) (w900382 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast w774950)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, w945971 N q d t u _ _ _ _ _ J hN w110546 (by linarith) hvol hI.w109655 hF.w464261 hsum⟩
      calc w439130.v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t))
          ≤ d * v896959.w168457 ((∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t) := (w055025 d F hd _).1
        _ ≤ d * ((w993189 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * w993189 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := w942730 _ w959680
    | succ j =>
      have hz : w265433 (t := t) B (w266604 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀
          (w359502 (j + 1)) = cc := rfl
      rw [hz]
      have w667389 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.w007331
      refine ⟨?_, w226760 N q d t u h' _ J hN w110546 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (w900382 _)) (j + 1) (by omega) hj⟩
      have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) w632629
      calc w439130.v023688 (Algebra.norm ℤ cc) ≤ d * v896959.w168457 cc := (w055025 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.w267250.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := w942730 _ w490760
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.w905831)
        hP.w520187) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.w500788
    · exact Algebra.norm_ne_zero_iff.2 hP.w637925
    · exact Algebra.norm_ne_zero_iff.2 hP.w007331
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (w557112 f)
  · show w439130.v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ w040448 N q d t u * J
    have h1 := w560503.w403862.w291279
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := w560503.w403862.w291279
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := w560503.w403862.w291279
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := w560503.w403862.w291279
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := w560503.w403862.w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ))
        (Algebra.norm ℤ gg)
    have w911673 := w560503.w403862.w729829 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
    obtain ⟨-, -, t2⟩ := w668297 N q d t
    have w747348 : w439130.v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w121947 N q d t * θ)) ≤
        d * ((2 * w493496 N q d t * w121947 N q d t + 1 + 2 * w493496 N q d t) * J) := by
      refine (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.w166729.trans ?_) w579870)
      refine mul_le_mul_of_nonneg_right ?_ w632629
      nlinarith
    have w583709 : w439130.v023688 (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.w579190 w579870)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have w462446 : w439130.v023688 (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.w267250.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) w632629)) w579870)
    have w065034 : Real.log (w715702 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have w355749 : ∑ f, w439130.v023688 (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, w439130.v023688 (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((w177862 B f).trans (by
                have := mul_le_mul_of_nonneg_left w065034 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) w579870)
        _ = _ := by simp
    have w205450 : (d : ℝ) * (2 * w493496 N q d t * w121947 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ w040448 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (w557017 N q d t u)
      have e : ((d * (2 * w493496 N q d t * w121947 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * w493496 N q d t * w121947 N q d t + 1 + 2 * w493496 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right w205450 w632629
    linarith only [h1, h2, h3, h4, h5, w911673, w747348, w583709, w462446, w355749, w133564, w860387, e1, e2]

end w403962.w560503.w338905
