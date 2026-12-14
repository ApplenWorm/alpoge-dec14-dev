import P.M52899
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130 MvPolynomial w403862

section Field
variable {F : Type} [Field F] [NumberField F]

namespace w403862
variable {σ : Type}

theorem w417670 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : w366717 p ≤ a)
    (hq : w366717 q ≤ b) : w366717 (p * q) ≤ a * b :=
  (w320811 p q).trans (mul_le_mul hp hq (w018911 q) ((w018911 p).trans
      hp))

theorem w447267 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : w366717 p ≤ a)
    (hq : w366717 q ≤ b) : w366717 (p + q) ≤ a + b :=
  (w004567 p q).trans (add_le_add hp hq)

theorem w991104 {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : w366717 p ≤ a)
    (hq : w366717 q ≤ b) : w366717 (p - q) ≤ a + b :=
  (w590776 p q).trans (add_le_add hp hq)

theorem w645635 {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : w366717 p ≤ a) (n : ℕ) :
    w366717 (p ^ n) ≤ a ^ n :=
  (w518062 p n).trans (pow_le_pow_left₀ (w018911 p) hp n)

theorem w332522 (v : σ) (n : ℕ) : w366717 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (w645635 (w969787 v) n).trans (by rw [one_pow])

theorem w886322 (M : ℤ) : w366717 (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (w439130.v023688 M) := by
  rw [w881142]
  exact w958100 M

end w403862

theorem w274596 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ w715702 B := by
  unfold w715702
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem w038468 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ w715702 B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem w859184 (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    w366717 (w754774 (𝓞 F) B f i b : MvPolynomial (w549288 N q d r₁) (𝓞 F)) ≤ N * w715702 B := by
  unfold w754774
  refine (w580061 _ _).trans ?_
  calc ∑ j : Fin N, w366717 (C (B f i j) * X (w549288.y b j) : MvPolynomial (w549288 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, w715702 B * 1 := Finset.sum_le_sum fun j _ =>
        w403862.w417670 (by
            rw [w881142]; exact w274596 B f i j)
          (w969787 _)
    _ = N * w715702 B := by simp

private theorem w606636 (j : Fin N) :
    w366717 (w316436 (𝓞 F) j : MvPolynomial (w549288 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold w316436
  have h1 : w366717 ((-1 : MvPolynomial (w549288 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (w403862.w645635 (a := 1) (by
        rw [w190183]; exact w558145) _).trans
      (by rw [one_pow])
  have h2 := w680082 (Matrix.of fun b i : Fin (N - 1) =>
    (X (w549288.y b (w539149 j i)) : MvPolynomial (w549288 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact w969787 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := w403862.w417670 h1 h2
    _ = _ := one_mul _

private theorem w414561 (G : w111218 N q r₁ → ℕ) (g : w111218 N q r₁) :
    w366717 (X (w549288.A g) * w203002 (𝓞 F) G g : MvPolynomial (w549288 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold w203002
  calc _ ≤ 1 * 1 := w403862.w417670 (w969787 _)
        ((w587745 _ _).trans (Finset.prod_le_one₀ (fun _ _ => w018911 _)
          (fun g' _ => w403862.w332522 _ _)))
    _ = 1 := one_mul 1

def w362311 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (w851471 N q d t + 1) * ((w823957 N q t : ℝ) + 1) * w715702 B *
    Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q t) * Real.exp (w439130.v023688 M₀)

theorem w267374 {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 :
    Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (w610183 : w403562 ≤ d) (j₁ j₂ : Fin N) (x : w813276 N q d (w818331 N t)) :
    w366717 (w313563 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x) ≤ 2 * w362311 N q d t B M M₀ := by
  have hH : 1 ≤ w715702 B := w038468 B
  have w006910 : 1 ≤ Real.exp (w439130.v023688 M) := Real.one_le_exp (w403862.w796135 M)
  have w476481 : 1 ≤ Real.exp (w439130.v023688 M₀) := Real.one_le_exp (w403862.w796135 M₀)
  have w203289 : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have w804405 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have w392273 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) w804405
  have w489701 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (w851471 N q d t + 1) := one_le_pow₀ (by linarith)
  have w739702 : (d : ℝ) ^ (w851471 N q d t) ≤ ((d : ℝ) + 1) ^ (w851471 N q d t + 1) :=
    (pow_le_pow_left₀ w579870 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have w319989 : (w403562 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (w851471 N q d t + 1) :=
    (by have : (w403562 : ℝ) ≤ d := by exact_mod_cast w610183
        linarith : (w403562 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have w404670 : (0 : ℝ) ≤ w823957 N q t := Nat.cast_nonneg _
  have w857782 : (1 : ℝ) ≤ (w823957 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (w439130.v023688 M) ^ (w818331 N t) ≤ Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q t) :=
    pow_le_pow_right₀ w006910 (Nat.le_add_right _ _)
  have hMg : Real.exp (w439130.v023688 M) ^ (w710829 N q t) ≤ Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q t) :=
    pow_le_pow_right₀ w006910 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q t) := one_le_pow₀ w006910
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (w851471 N q d t + 1) → a₃ ≤ (w823957 N q t : ℝ) + 1 →
      a₄ ≤ w715702 B → a₅ ≤ Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q
          t) → a₆ ≤ Real.exp (w439130.v023688 M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ w362311 N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ w405401 w020633
    unfold w362311
    gcongr
  have hP1 : 1 ≤ w362311 N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      w203289 hD1 w857782 hH hM1 w476481
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show w366717 (X (w549288.n ρ i b) - X (w549288.f670928 ρ) * w754774 (𝓞 F) B (w546357 ρ) i b : MvPolynomial
      (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
    have hb := w403862.w991104 (w969787 (F := F) (w549288.n ρ i b : w549288 N q
        d (w818331 N t)))
      (w403862.w417670 (w969787 (F := F) (w549288.f670928 ρ : w549288 N q d (w818331 N
          t)))
        (w859184 (d := d) (r₁ := w818331 N t) B (w546357 ρ) i b))
    have := hP N 1 1 (w715702 B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one w804405 hD1 w857782 le_rfl hM1 w476481
    exact hb.trans (by nlinarith)
  · show w366717 (X (w549288.n' ρ) - X (w549288.f670928 ρ) * X w549288.w456816 : MvPolynomial (w549288 N q d (w818331 N
      t)) (𝓞 F)) ≤ _
    have hb := w403862.w991104 (w969787 (F := F) (w549288.n' ρ : w549288 N q d
        (w818331 N t)))
      (w403862.w417670 (w969787 (F := F) (w549288.f670928 ρ : w549288 N q d (w818331 N
          t)))
        (w969787 (F := F) (w549288.w456816 : w549288 N q d (w818331 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show w366717 (X w549288.v034202 - (∑ ρ : Fin d, X (w549288.f670928 ρ)) ^ w851471 N q d t * X w549288.w456816 :
        MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
      have hs : w366717 (∑ ρ : Fin d, X (w549288.f670928 ρ) : MvPolynomial (w549288 N q d (w818331 N t)) (𝓞
          F)) ≤ d :=
        (w580061 _ _).trans ((Finset.sum_le_sum fun ρ _ => w969787 _).trans (by
            simp))
      have hb := w403862.w991104 (w969787 (F := F) (w549288.v034202 : w549288 N q d
          (w818331 N t)))
        (w403862.w417670 (w403862.w645635 hs (w851471 N q d t))
          (w969787 (F := F) (w549288.w456816 : w549288 N q d (w818331 N t))))
      have := hP 1 ((d : ℝ) ^ w851471 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          w579870 _) zero_le_one zero_le_one
        zero_le_one zero_le_one w203289 w739702 w857782 hH hM1 w476481
      exact hb.trans (by nlinarith)
    · show w366717 (X w549288.v054334 - X w549288.v034202 * ∏ g : w111218 N q (w818331 N t), X (w549288.u g) ^
        w598375 N q t g :
        MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
      have hp : w366717 (∏ g : w111218 N q (w818331 N t), X (w549288.u g) ^ w598375 N q t g :
          MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ 1 :=
        (w587745 _ _).trans (Finset.prod_le_one₀ (fun _ _ => w018911 _)
          (fun g _ => w403862.w332522 _ _))
      have hb := w403862.w991104 (w969787 (F := F) (w549288.v054334 : w549288 N q d
          (w818331 N t)))
        (w403862.w417670 (w969787 (F := F) (w549288.v034202 : w549288 N q d (w818331 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show w366717 (C (M : 𝓞 F) ^ w818331 N t * w754774 (𝓞 F) B g.1 i b -
      X (w549288.u g) ^ (g.2 i : ℕ) * X (w549288.y' g i b) : MvPolynomial (w549288 N q d (w818331 N t)) (𝓞
          F)) ≤ _
    have hb := w403862.w991104
      (w403862.w417670 (w403862.w645635
        (w403862.w886322 (σ := w549288 N q d (w818331 N t)) M) (w818331 N t))
        (w859184 (d := d) (r₁ := w818331 N t) B g.1 i b))
      (w403862.w417670
        (w403862.w332522 (F := F) (w549288.u g : w549288 N q d (w818331 N t)) (g.2 i : ℕ))
        (w969787 (F := F) (w549288.y' g i b : w549288 N q d (w818331 N t))))
    have := hP N 1 1 (w715702 B) (Real.exp (w439130.v023688 M) ^ w818331 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one w804405 hD1 w857782 le_rfl hMr w476481
    have e : Real.exp (w439130.v023688 M) ^ w818331 N t * (N * w715702 B) =
        (N : ℝ) * 1 * 1 * w715702 B * Real.exp (w439130.v023688 M) ^ w818331 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show w366717 ((∑ g : w111218 N q (w818331 N t), X (w549288.A g) * w203002 (𝓞 F) (w598375 N q t) g) -
        C (M : 𝓞 F) ^ w710829 N q t : MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
      have hs : w366717 (∑ g : w111218 N q (w818331 N t), X (w549288.A g) * w203002 (𝓞 F) (w598375 N q t)
          g :
          MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ w823957 N q t :=
        (w580061 _ _).trans ((Finset.sum_le_sum fun g _ =>
            w414561 _ _).trans
          (by simp [w823957, w111218, Fintype.card_prod, Fintype.card_fun]))
      have hb := w403862.w991104 hs (w403862.w645635
        (w403862.w886322 (σ := w549288 N q d (w818331 N t)) M) (w710829 N q t))
      have h1 := hP 1 1 (w823957 N q t) 1 1 1 zero_le_one zero_le_one w404670 zero_le_one zero_le_one
          zero_le_one
        w203289 hD1 (by linarith) hH hM1 w476481
      have h2 := hP 1 1 1 1 (Real.exp (w439130.v023688 M) ^ w710829 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one w203289 hD1 w857782 hH hMg w476481
      exact hb.trans (by nlinarith)
    · show w366717 (C (M₀ : 𝓞 F) * w316436 (𝓞 F) j₁ - X w549288.g * X w549288.a : MvPolynomial (w549288 N q
        d (w818331 N t)) (𝓞 F)) ≤ _
      have hb := w403862.w991104
        (w403862.w417670 (w403862.w886322 (σ := w549288 N q d (w818331
            N t)) M₀)
          (w606636 (F := F) (q := q) (d := d) (r₁ := w818331 N t) j₁))
        (w403862.w417670 (w969787 (F := F) (w549288.g : w549288 N q d (w818331 N t)))
          (w969787 (F := F) (w549288.a : w549288 N q d (w818331 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (w439130.v023688
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le w489701 hD1 w857782 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show w366717 (C (M₀ : 𝓞 F) * (w316436 (𝓞 F) j₂ + C (w403562 : 𝓞 F) * w316436 (𝓞 F) j₁) -
        X w549288.g * X w549288.v337716 : MvPolynomial (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
      have hx := w403862.w447267 (w606636 (F := F) (q := q) (d := d)
          (r₁ := w818331 N t) j₂)
        (w403862.w417670 (p := (C (w403562 : 𝓞 F) : MvPolynomial (w549288 N q d (w818331 N
            t)) (𝓞 F))) (a := (w403562 : ℝ))
          (by rw [w881142]; exact w656941 (F := F) w403562)
          (w606636 (F := F) (q := q) (d := d) (r₁ := w818331 N t) j₁))
      have hb := w403862.w991104
        (w403862.w417670 (w403862.w886322 (σ := w549288 N q d (w818331
            N t)) M₀) hx)
        (w403862.w417670 (w969787 (F := F) (w549288.g : w549288 N q d (w818331 N t)))
          (w969787 (F := F) (w549288.v337716 : w549288 N q d (w818331 N t))))
      have := hP ((N - 1).factorial) ((w403562 : ℝ) + 1) 1 1 1 (Real.exp (w439130.v023688
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le w489701 w319989 w857782 hH
            hM1 le_rfl
      have e : Real.exp (w439130.v023688 M₀) * (((N - 1).factorial : ℝ) + (w403562 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((w403562 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (w439130.v023688 M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show w366717 (X w549288.v356608 * X w549288.a + X w549288.v356603 * X w549288.v337716 - C (M₀ : 𝓞 F) : MvPolynomial
        (w549288 N q d (w818331 N t)) (𝓞 F)) ≤ _
      have hb := w403862.w991104 (w403862.w447267
          (w403862.w417670 (w969787 (F := F) (w549288.v356608 : w549288 N q d (w818331 N
              t)))
            (w969787 (F := F) (w549288.a : w549288 N q d (w818331 N t))))
          (w403862.w417670 (w969787 (F := F) (w549288.v356603 : w549288 N q d (w818331 N
              t)))
            (w969787 (F := F) (w549288.v337716 : w549288 N q d (w818331 N t)))))
        (w403862.w886322 (σ := w549288 N q d (w818331 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (w439130.v023688 M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le w392273 hD1 w857782 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem w792253 {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * w362311 N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((w851471 N q d t + 1 : ℕ) : ℝ) * d +
      (((w051587 N q : ℕ) : ℝ) * 1 + (N : ℝ) * w818331 N t) + Real.log (w715702 B) +
      ((w818331 N t + w710829 N q t : ℕ) : ℝ) * w439130.v023688 M + w439130.v023688 M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have w872374 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (w851471 N q d t + 1) ≤ Real.exp (((w851471 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ w051587 N q := by
    have w376869 : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt w376869 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (w823957 N q t : ℝ) + 1 ≤ Real.exp (((w051587 N q : ℕ) : ℝ) * 1 + (N : ℝ) * w818331 N t) := by
    have hr : ((w818331 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * w818331 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (w818331 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((w818331 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (w818331 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((w051587 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ w051587 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ w051587 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (w823957 N q t : ℝ) = q * ((w818331 N t : ℝ) + 1) ^ N := by
        unfold w823957; push_cast; ring
    rw [hn, Real.exp_add]
    have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((w818331 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((w818331 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : w715702 B ≤ Real.exp (Real.log (w715702 B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (w038468 B))).ge
  have w152520 : 0 ≤ w715702 B := le_trans zero_le_one (w038468 B)
  have hMk : Real.exp (w439130.v023688 M) ^ (w818331 N t + w710829 N q t) =
      Real.exp (((w818331 N t + w710829 N q t : ℕ) : ℝ) * w439130.v023688 M) := (Real.exp_nat_mul _ _).symm
  unfold w362311
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (w851471 N q d t + 1) * ((w823957 N q t : ℝ) + 1) *
         w715702 B *
        Real.exp (((w818331 N t + w710829 N q t : ℕ) : ℝ) * w439130.v023688 M) * Real.exp (w439130.v023688 M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((w851471 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((w051587 N q : ℕ) : ℝ) * 1 + (N : ℝ) * w818331 N t) * Real.exp (Real.log (w715702
            B)) *
        Real.exp (((w818331 N t + w710829 N q t : ℕ) : ℝ) * w439130.v023688 M) * Real.exp (w439130.v023688 M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def w578262 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + w907265 N q t + w818331 N t + w493496 N q d t + w391680 N q d t + w851471 N q d t + w710829 N q t +
    w376178 N q d t + w457337 N q d t + w540520 N q d t u + w494067 N q d t u (d + 1) + w970884 N q d t u (d +
        1) +
    w951485 N q d t + w823957 N q t + 10

theorem w338720 (N q d t u : ℕ) : w898457 N q d t u = w578262 N q d t u ^ 8 := rfl

theorem w818159 (N q d t u : ℕ) :
    N ≤ w578262 N q d t u ∧ q ≤ w578262 N q d t u ∧ d ≤ w578262 N q d t u ∧ w493496 N q d t ≤ w578262 N q
        d t u ∧
      w851471 N q d t ≤ w578262 N q d t u ∧ w951485 N q d t ≤ w578262 N q d t u ∧ 10 ≤ w578262 N q d t u := by
  unfold w578262
  omega

theorem w356844 (N q d t u : ℕ) : 20 * w578262 N q d t u ^ 4 ≤ w898457 N q d t u := by
  rw [w338720]
  have h := (w818159 N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ w578262 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * w578262 N q d t u ^ 4 ≤ w578262 N q d t u ^ 4 * w578262 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = w578262 N q d t u ^ 8 := by ring

end Field
end w403962.w560503
