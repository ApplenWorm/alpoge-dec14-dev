import P.M97191
import P.M32123
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem w361858 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (w754774 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact w208885 _)

theorem w726197 (j : Fin N) :
    (w316436 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (w549288 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [w226105, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => w208885 _
    _ = N - 1 := by simp

theorem w107062 {G : w111218 N q r₁ → ℕ} {w141995 : ℕ} (hG : ∀ g, G g ≤ w141995)
    (s : Finset (w111218 N q r₁)) :
    (∏ g ∈ s, (X (w549288.u g) : MvPolynomial (w549288 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (w111218 N q r₁) * w141995 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (w208885 _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : w111218 N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : w111218 N q r₁, w141995 := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (w111218 N q r₁) * w141995 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem w232375 (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ)
    (w403562 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : w111218 N q r₁ → ℕ) (w413139 w141995 : ℕ) (hG : ∀ g, G g ≤ w141995)
    (x : w813276 N q d r₁) :
    (w693312 R B w546357 M M₀ w403562 j₁ j₂ e G w413139 x).totalDegree ≤
      Fintype.card (w111218 N q r₁) * w141995 + e + r₁ + N + 3 := by
  have hX : ∀ l : w549288 N q d r₁, (X l : MvPolynomial (w549288 N q d r₁) R).totalDegree ≤ 1 :=
    w208885
  have w477127 : ∀ l l' : w549288 N q d r₁, (X l * X l' : MvPolynomial (w549288 N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (w549288 N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have w222260 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (w549288 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (w316436 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    w726197
  have hP := w107062 (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (w549288.f670928 ρ); have := w361858 (d := d) (r₁ := r₁) B (w546357 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((w477127 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (w549288.f670928 ρ) : MvPolynomial (w549288 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (w549288.f670928 ρ) : MvPolynomial (w549288 N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX w549288.w456816
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX w549288.v034202
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := w222260 (M : R) r₁
      have := w361858 (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (w549288.u g) : MvPolynomial (w549288 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (w549288.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [w222260]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (w549288.A g)
      have hw : (w203002 (d := d) R G g).totalDegree ≤ Fintype.card (w111218 N q r₁) * w141995 := hP _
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
      exact (totalDegree_add _ _).trans (max_le ((w477127 _ _).trans (by omega)) ((w477127 _ _).trans (by
          omega)))

end

theorem w118744 (N q t : ℕ) (g : w111218 N q (w818331 N t)) : w598375 N q t g ≤ w710829 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * w818331 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, w818331 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * w818331 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold w598375 w710829
  calc w852908 N q t * (∑ i, (g.2 i : ℕ) - 1) - w786239 N q ≤ w852908 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ w852908 N q t * (N * w818331 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = w852908 N q t * N * w818331 N t := by rw [mul_assoc]

theorem w385657 (N q d t u : ℕ) : Monotone (w494067 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [w494067]
  · show w494067 N q d t u (j + 1) ≤ w494067 N q d t u (j + 1) + w457337 N q d t +
      (d - 1) * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u)
    omega

theorem w166704 (N q d t u : ℕ) : ∃ S : ℕ, w898457 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    w907265 N q t ≤ S ∧ w818331 N t ≤ S ∧ w391680 N q d t ≤ S ∧ w851471 N q d t ≤ S ∧ w710829 N q t ≤ S ∧
    w823957 N q t ≤ S ∧ w970884 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem w157350 : w252514 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := w166704 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have w273526 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have w101924 : w823957 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (w111218 N q (w818331 N t)) = w823957 N q t := by
    simp [w111218, w823957]
  have hL : Fintype.card (w549288 N q d (w818331 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      w823957 N q t + w823957 N q t * (N * (N - 1)) + w823957 N q t + 8 := by
    simp only [w549288, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (w813276 N q d (w818331 N t)) = d * (N * (N - 1)) + d + 2 +
      w823957 N q t * (N * (N - 1)) + 4 := by
    simp only [w813276, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨w804698 hS ?_, w804698 hS ?_, w804698 hS (by omega),
    w804698 hS (by omega), fun j hj => w804698 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [w765310]; omega
    · have hj' : w494067 N q d t u (j + 1) ≤ w494067 N q d t u d := w385657 N q d t u (by omega)
      have : w765310 N q d t u (j + 1) ≤ w970884 N q d t u (d + 1) := by
        simp only [w765310, w970884, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B w546357 M M₀ w403562 j₁ j₂ x
    refine (w232375 B w546357 M M₀ w403562 j₁ j₂ _ _ _ _ (w118744 N q t) x).trans
      (w804698 hS ?_)
    have w743664 : w823957 N q t * w710829 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem w506782 : w194353 := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold w758976
  linarith

end w403962.w560503
