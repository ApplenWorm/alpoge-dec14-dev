import P.M42423
import P.M32123

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem w444094 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (w327987 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact w208885 _)

theorem w662090 (j : Fin N) :
    (w947365 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (w295913 N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [w226105, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => w208885 _
    _ = N - 1 := by simp

theorem w949427 (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, w316148 (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (w316148 (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (w208885 _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem w874444 (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ)
    (w403562 : ℕ) (j₁ j₂ : Fin N) (e G w413139 r : ℕ) (x : w291855 N q d) :
    (w826097 R B w546357 M M₀ w403562 j₁ j₂ e G w413139 r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : w295913 N q d, (X l : MvPolynomial (w295913 N q d) R).totalDegree ≤ 1 :=
    w208885
  have w477127 : ∀ l l' : w295913 N q d, (X l * X l' : MvPolynomial (w295913 N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (w295913 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have w222260 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (w295913 N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (w947365 (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    w662090
  have hP := w949427 (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (w295913.f670928 ρ); have := w444094 (d := d) B (w546357 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((w477127 _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (w295913.f670928 ρ) : MvPolynomial (w295913 N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (w295913.f670928 ρ) : MvPolynomial (w295913 N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX w295913.w456816
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX w295913.v034202
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := w222260 (M : R) r
      have := w444094 (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (w295913.u g i) : MvPolynomial (w295913 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (w295913.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [w222260]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (w295913.A g)
      have hw : (w275360 (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((w477127 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((w477127 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((w477127 _ _).trans (by omega))
          ((w477127 _ _).trans (by omega)))

end

theorem w761676 (N q d t u : ℕ) : Monotone (w048044 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [w048044]
  · show w048044 N q d t u (j + 1) ≤ w048044 N q d t u (j + 1) + w844545 N q d t +
      (d - 1) * (4 * (w048044 N q d t u (j + 1) + w844545 N q d t) + 2 + w609865 N q d t u)
    omega

theorem w572397 (N q d t u : ℕ) : ∃ S : ℕ, w040448 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    w401937 N q t ≤ S ∧ w362988 N q t ≤ S ∧ w757562 N q d t ≤ S ∧ w121947 N q d t ≤ S ∧ w492922 N q t ≤ S ∧
    w016952 N q t ≤ S ∧ w041529 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem w981804 : w053008 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := w572397 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have w273526 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have w101924 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (w295913 N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      w016952 N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [w295913, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, w016952]
    ring
  have hR : Fintype.card (w291855 N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [w291855, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨w804698 hS ?_, w804698 hS ?_, w804698 hS (by omega),
    w804698 hS (by omega), fun j hj => w804698 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [w055593]; omega
    · have hj' : w048044 N q d t u (j + 1) ≤ w048044 N q d t u d := w761676 N q d t u (by omega)
      have : w055593 N q d t u (j + 1) ≤ w041529 N q d t u (d + 1) := by
        simp only [w055593, w041529, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B w546357 M M₀ w403562 j₁ j₂ x
    refine (w874444 B w546357 M M₀ w403562 j₁ j₂ _ _ _ _ x).trans
      (w804698 hS ?_)
    have w743664 : q * N * w988487 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((w065864 q t (by omega)).trans hG)).trans h2
    omega

end w403962.w560503.w338905
