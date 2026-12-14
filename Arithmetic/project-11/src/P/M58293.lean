import P.M34524
import P.M44980
import P.M05810
section

noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130

variable {p : ℕ} [Fact p.Prime]
section w178321
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem w017488 (hL : w772955) (i : Fin d) (a : Fin (N - 1) → WittVector p
    (w080701.w702044 p))
    {P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1} {γ : ℝ} (hP : P ∈ w271546 p _
        (w080701.w702044 p) 1 γ) :
    ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
        a) P ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 γ := by
  have h := w278486 (fun _ : Fin N => w907265 N q t + 1) (fun _ : w549288 N q d (w818331 N t) ×
      Fin d => w907265 N q t + 1)
    (w678172 p N q d t (w907265 N q t + 1) i a) zero_le_one (fun l j hj => w606670.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (w080701.w702044 p) _ (w907265 N q t + 1) (Fin (N - 1)) a (fun b => (w549288.y
          b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem w833926 {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem w621402 (hL : w772955) (hS : w348946) (hF : w172714)
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357
        : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265
        N q t + 1) (γ : ℝ)
    (w557112 : (σ i (B (w546357 ρ₀)).det).coeff 0 ≠ 0) (w116809 : P ∈ w548977 p _ (w080701.w702044 p) 1 γ) (w528902 : 0 ≤
        γ)
    (hγ : γ ≤ w376178 N q d t) (w629492 : (W : ℝ) = γ * (p : ℝ) ^ w907265 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (z : w300491 p (Fin N) S) (x : S),
      ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (fun j => WittVector.teichmuller p x *
          z j) P =
        x ^ W * ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) z P)
    (w621878 : (w907265 N q t + 1) * w376178 N q d t + w391680 N q d t ≤ cn ρ₀) (hsum : ∑ ρ, cn ρ = w851471 N q d t *
        w391680 N q d t) :
    (∏ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.f670928 ρ, i)) ^ cn ρ) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i)) ^ w391680 N q d t *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P -
      w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ cn W a P ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u) (w825996 p N q d t σ B w546357 M M₀ w403562
          j₁ j₂ (w907265 N q t + 1)) *
        w271546 p _ (w080701.w702044 p) 1 (w973357 N q d t) := by
  classical
  have w236722 : w391680 N q d t ≤ cn ρ₀ := by omega
  have w571209 : (w907265 N q t + 1) * W ≤ p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) := by
    have h1 : (W : ℝ) ≤ w376178 N q d t * (p : ℝ) ^ w907265 N q t := by
      rw [w629492]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have w860464 : W ≤ w376178 N q d t * p ^ w907265 N q t := by exact_mod_cast h1
    have h2 : (w907265 N q t + 1) * w376178 N q d t ≤ cn ρ₀ - w391680 N q d t := by omega
    calc (w907265 N q t + 1) * W ≤ (w907265 N q t + 1) * (w376178 N q d t * p ^ w907265 N q
           t) := Nat.mul_le_mul_left _ w860464
      _ = p ^ w907265 N q t * ((w907265 N q t + 1) * w376178 N q d t) := by ring
      _ ≤ p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) := Nat.mul_le_mul_left _ h2
  have w755456 : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
      (w549288.f670928 ρ₀, i)) =
      X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ p ^ w907265 N q t := w399422 _ _
  have w354342 : p ^ w907265 N q t * cn ρ₀ = (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) *
      W) +
      (w907265 N q t + 1) * W + p ^ w907265 N q t * w391680 N q d t := by
    rw [Nat.sub_add_cancel w571209, ← Nat.mul_add, Nat.sub_add_cancel w236722]
  have hsplit : (∏ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
      p)
      (X (w549288.f670928 ρ, i)) ^ cn ρ) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i)) ^ w391680 N q d t *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
          (w080701.w702044 p)
        (X (w549288.f670928 ρ, i)) ^ cn ρ) *
        X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t +
            1) * W)) *
      ((w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.f670928 ρ₀, i)) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i))) ^ w391680 N q d t *
      (X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ ((w907265 N q t + 1) * W) *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, w755456, ← pow_mul, ←
        pow_mul, w354342,
      pow_add, pow_add]
    ring
  have hchain := w687291 N q d t hF σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ w557112 a P W hWs
  have w931161 := w548514 hS (w986777 hL (w784456 p N q d σ B i (w546357 ρ₀)) w116809)
  have w369475 : ((w907265 N q t : ℝ) + 1) * γ ≤ w898457 N q d t u := by
    have h1 : (((w907265 N q t + 1) * w376178 N q d t : ℕ) : ℝ) ≤ w898457 N q d t u := by
        exact_mod_cast w530594 N q d t u
    push_cast at h1
    nlinarith
  have w966046 : ∀ j, ∀ l < w907265 N q t + 1, (w650828 p N q d t i ρ₀ a j).coeff l ∈
      w271546 p _ (w080701.w702044 p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1))) := by
    intro j l hl
    have h := w593328 N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [w833926] at h
  have hE : ∀ j, ∀ l < w907265 N q t + 1, (w507187 p N q d t i ρ₀ a j).coeff l ∈
      w548977 p _ (w080701.w702044 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [w507187, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [w507187, Fin.cases_succ]
      exact w423200.2 fun a' ha' =>
        (hL p (w080701.w702044 p) _ (w907265 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : w813276 N q d (w818331 N t)), i)) l hl a' ha').2
  have w352566 : ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1)
      (w650828 p N q d t i ρ₀ a + w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a)
        (w912127 p N q d t σ B i (w546357 ρ₀) P) - w954045 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a P ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u) (w825996 p N q d t σ B w546357 M M₀ w403562
          j₁ j₂ (w907265 N q t + 1)) *
        w271546 p _ (w080701.w702044 p) 1 (1 * (((w907265 N q t : ℝ) + 1) * γ)) :=
    w456605 (w912127 p N q d t σ B i (w546357 ρ₀) P) w931161 w369475 zero_le_one
      (w650828 p N q d t i ρ₀ a) (w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a)
      (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) (w507187 p N q d t i ρ₀
          a) w966046 hE (fun _ => rfl)
  have w759487 : (∏ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
      (X (w549288.f670928 ρ, i)) ^ cn ρ) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i)) ^ w391680 N q d t *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P -
      w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
          (w080701.w702044 p)
        (X (w549288.f670928 ρ, i)) ^ cn ρ) *
        X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t +
            1) * W)) *
      ((((w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.f670928 ρ₀, i)) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i))) ^ w391680 N q d t -
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.n' ρ₀, i)) ^
          w391680 N q d t)) *
      (X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ ((w907265 N q t + 1) * W) *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
          1) (w080701.w702044 p)
        (X (w549288.f670928 ρ, i)) ^ cn ρ) *
        X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t +
            1) * W)) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.n' ρ₀, i)) ^
          w391680 N q d t) *
      (ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1)
        (w650828 p N q d t i ρ₀ a + w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a)
          (w912127 p N q d t σ B i (w546357 ρ₀) P) - w954045 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a P)
              := by
    rw [hsplit, w259959, ← hchain]
    ring
  rw [w759487]
  have w578897 := w495725 w629492 w236722 w571209
  have w664007 : (∏ ρ ∈ Finset.univ.erase ρ₀, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q
      t + 1)
      (w080701.w702044 p) (X (w549288.f670928 ρ, i)) ^ cn ρ) *
      X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1)
          * W) ∈
      w271546 p _ (w080701.w702044 p) 1 (((w851471 N q d t * w391680 N q d t : ℕ) : ℝ) - w391680 N q d t - ((w907265 N q
              t : ℝ) + 1) * γ) := by
    have h1 := w195122 (K := w080701.w702044 p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.f670928 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => w447312 (w907265 N q t) 1 _)
    have h2 := w640214 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin
        d) (w907265 N q t) 1 (w549288.f670928 ρ₀, i)
      (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) * W)
    refine w688939 (le_of_eq ?_) (w294710 h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((w851471 N q d t * w391680 N q d t : ℕ) :
        ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((w851471 N q d t * w391680 N q d t
          : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : w549288 N q d (w818331 N t) × Fin d → ℝ) (w549288.f670928 ρ₀, i) / (p : ℝ) ^ w907265 N q t) =
        (cn ρ₀ : ℝ) - w391680 N q d t - ((w907265 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, w578897]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have w473490 := w100913 N q d t
  have w857524 : (w391680 N q d t : ℝ) * (w851471 N q d t + 1) + w376178 N q d t + 1 ≤ w973357 N q d t := by
      exact_mod_cast w473490
  have w857782 : (1 : ℝ) ≤ w391680 N q d t := by
    have := w191006 N q d t
    have h4 : 1 ≤ w391680 N q d t := by omega
    exact_mod_cast h4
  have w460386 : ((w851471 N q d t * w391680 N q d t : ℕ) : ℝ) = (w851471 N q d t : ℝ) * w391680 N q d t := by
      push_cast; ring
  refine add_mem ?_ ?_
  · have hx : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
      (w549288.f670928 ρ₀, i)) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i)) ∈
        w271546 p _ (w080701.w702044 p) 1 2 := by
      have h := w294710 (w447312 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d
          (w818331 N t) × Fin d) (w907265 N q t) 1 (w549288.f670928 ρ₀, i))
        (w447312 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d)
            (w907265 N q t) 1 (w549288.w456816, i))
      refine w688939 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.n' ρ₀, i)) ∈
        w271546 p _ (w080701.w702044 p) 1 2 :=
      w688939 (by simp only [Pi.one_apply]; norm_num) (w447312 (p := p) (K :=
          w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) 1 _)
    have w745764 : X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ ((w907265 N q t + 1) * W) *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P ∈
        w271546 p _ (w080701.w702044 p) 1 (((w907265 N q t : ℝ) + 1) * γ + γ) := by
      refine w688939 (le_of_eq ?_) (w294710 (w640214 (p := p) (K := w080701.w702044
          p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) 1
        (w549288.f670928 ρ₀, i) ((w907265 N q t + 1) * W)) (w017488 N q d t hL i a
            (w744031 w116809)))
      have hp : (p : ℝ) ^ w907265 N q t ≠ 0 := pow_ne_zero _ (by
          exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, w629492]
      push_cast
      field_simp
    have hrel : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.f670928 ρ₀, i)) *
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.w456816, i)) -
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.n' ρ₀, i)) ∈
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (w043409 N q d t u σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀)
    have h := w205499 (w923914 (by norm_num) hx hy w745764 hrel (w391680 N q d
        t)) w664007
    refine w200781 ?_ h
    nlinarith [w460386, w857524, hγ, w857782]
  · have w945794 := w539713 (w447312 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d
      (w818331 N t) × Fin d) (w907265 N q t) 1 (w549288.n' ρ₀, i)) (w391680 N q d t)
    have h := w205499 w352566 (w294710 w664007 w945794)
    refine w200781 ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [w460386, w857524, hγ, w857782]
end w178321

section main

theorem w005354 {m N : ℕ} {P' : v129527 (w080701.w702044 p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ w548977 p _ (w080701.w702044 p) 1 D)
    (hfr : ∀ k, P' ∈ w360719 p _ (w080701.w702044 p) (w502878 {k}) L) (hD : D ≤ N * L + S0) (hc1 : ∀ k, c k
        ≤ 1) :
    P' ∈ w271546 p _ (w080701.w702044 p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine w606670.2 fun b hb => ?_
  have hd : ∀ k, L ≤ v957260 p (w502878 {k}) b := fun k => w910113.1 (hfr k) b hb
  have w561857 : ∑ k, v957260 p (w502878 {k}) b = D := by
    rw [← w423200.1 hP' b hb, w078473 1 b]
    simp
  rw [w078473]
  have hk : ∀ k, (w + c k) * v957260 p (w502878 {k}) b ≤ w * v957260 p (w502878 {k}) b + (c k * L + (v957260 p (w502878
      {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, w561857, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    w561857, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem w738098 (hL : w772955) (hS : w348946) (hR : w970549) (hT :
    w094305)
    (hF : w172714) : w927473 := by
  intro N q d t u hN hd p _ hpk R _ σ B w546357 M M₀ w403562 j₁ j₂ w557112 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, w657268, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, w629492, hWs⟩ := hT p (w080701.w702044 p) N (w907265 N q t) P γ hP
  have w629492 := w629492 hP0
  have w528902 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← w423200.1 hP b hb]
    exact w073840 (fun _ => zero_le_one) b
  have w810971 : ∀ f : Fin (w851471 N q d t * w391680 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = w851471 N q d t * w391680 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have w467251 : ∀ f : Fin (w851471 N q d t * w391680 N q d t) → Fin d, ∃ ρ,
      (w907265 N q t + 1) * w376178 N q d t + w391680 N q d t ≤ (Finset.univ.filter fun k => f k =
          ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ w606069 : Fin d, ((w907265 N q t + 1) * w376178 N q d t + w391680 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [w810971 f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        w013430] at h1
    exact lt_irrefl _ h1
  choose ρ₀ w150613 using w467251
  have he1 := w822562 N q t hd
  have heR : (0 : ℝ) < w851471 N q d t := by exact_mod_cast he1
  have w216720 : (4 : ℝ) + 4 * d * N ≤ w391680 N q d t := by exact_mod_cast w191006 N q d t
  have w473490 := w100913 N q d t
  have w857524 : (w391680 N q d t : ℝ) * (w851471 N q d t + 1) + w376178 N q d t + 1 ≤ w973357 N q d t := by
      exact_mod_cast w473490
  have w784540 : γ ≤ w376178 N q d t := hγ
  have w740301 : (w376178 N q d t : ℝ) = N * (w852908 N q t + w786239 N q) * w391680 N q d t := by
    unfold w376178; push_cast; ring
  refine ⟨∑ f, w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have w800715 := w803192 N q d t hL hR σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((w907265 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) (by
          norm_num)
      (by norm_num) (fun l => by rw [w833926]; simp) (by norm_num)
      (by
          rw [w833926]; exact w744031 (w548514 hS (w986777 hL _
              hP)))
    have h := w511705 N q d t σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _ (fun _ =>
        rfl) rfl w800715 (w810971 f)
    refine w688939 ?_ h
    have w236722 : w391680 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := w150613 f; omega
    have w571209 : (w907265 N q t + 1) * W ≤ p ^ w907265 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - w391680 N q d t) := by
      have h1 : (W : ℝ) ≤ w376178 N q d t * (p : ℝ) ^ w907265 N q t := by
        rw [w629492]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have w860464 : W ≤ w376178 N q d t * p ^ w907265 N q t := by exact_mod_cast h1
      have h2 : (w907265 N q t + 1) * w376178 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - w391680 N q d t := by
        have := w150613 f; omega
      calc (w907265 N q t + 1) * W ≤ (w907265 N q t + 1) * (w376178 N q d t * p ^ w907265 N q
             t) := Nat.mul_le_mul_left _ w860464
        _ = p ^ w907265 N q t * ((w907265 N q t + 1) * w376178 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have w578897 := w495725 w629492 w236722 w571209
    have e1 : ((p ^ w907265 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - w391680 N q d t) -
        (w907265 N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ w907265 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - w391680 N q d t -
          ((w907265 N q t : ℝ) + 1) * γ := by rw [mul_one_div, w578897]
    rw [e1]
    push_cast
    nlinarith [w857524, w784540, w528902]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((w493496 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (w851471 N q d t : ℝ)) with w846707
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ w493496 N q d t := by unfold w493496; omega
      rw [hA]; exact_mod_cast h
    have w198495 : t0 * w851471 N q d t = 1 / 2 := by rw [w846707]; field_simp
    have w547048 : 0 < t0 := by rw [w846707]; positivity
    set w656049 : ℝ := ((w907265 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((w852908 N q t : ℝ) * w391680 N q d t * ∑ k, c (ρ₀ f) k + N * w786239 N q * w391680 N q d t) with w898619
    have hP' := w986777 hL (w784456 p N q d σ B i (w546357 (ρ₀ f))) hP
    have w662433 : w912127 p N q d t σ B i (w546357 (ρ₀ f)) P ∈ w271546 p _ (w080701.w702044 p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) w656049 := by
      refine w801065 hS _ ?_
      have hw : (fun k : Fin N => (w907265 N q t : ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c
          (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N
              + 1) → ℝ) k.succ) =
          fun k => ((w907265 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := w005354 (w := ((w907265 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (w852908 N q t : ℝ) * w391680 N q d t) (S0 := N * w786239 N q * w391680 N q d t)
        (fun k => by have := hfr (w546357 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [w740301] at w784540; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine w688939 (le_of_eq ?_) h
      rw [w898619]
      try ring
    have w800715 := w803192 N q d t hL hR σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f) a P
      (fun x => w183004 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) (2 * A + t0
          + 2) 2
      (2 * A + t0 - 2 * d * N) w656049 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α :=
            ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) w662433
    have h := w511705 N q d t σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f) _ W a P (fun x => w183004 N q d
        t c h' x.1)
      (2 * A + t0) (3 * A - ((w852908 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * w786239 N q) + t0) _ (fun _ =>
          rfl) rfl w800715 (w810971 f)
    refine w688939 ?_ h
    rw [w296719 N q t u hd h']
    have w236722 : w391680 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := w150613 f; omega
    have w571209 : (w907265 N q t + 1) * W ≤ p ^ w907265 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - w391680 N q d t) := by
      have h1 : (W : ℝ) ≤ w376178 N q d t * (p : ℝ) ^ w907265 N q t := by
        rw [w629492]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have w860464 : W ≤ w376178 N q d t * p ^ w907265 N q t := by exact_mod_cast h1
      have h2 : (w907265 N q t + 1) * w376178 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - w391680 N q d t := by
        have := w150613 f; omega
      calc (w907265 N q t + 1) * W ≤ (w907265 N q t + 1) * (w376178 N q d t * p ^ w907265 N q
             t) := Nat.mul_le_mul_left _ w860464
        _ = p ^ w907265 N q t * ((w907265 N q t + 1) * w376178 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have w578897 := w495725 w629492 w236722 w571209
    have e1 : ((p ^ w907265 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - w391680 N q d t) -
        (w907265 N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ w907265 N q t) = (((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - w391680 N q d t -
          ((w907265 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← w578897]; ring
    rw [e1, w898619, ← hA]
    push_cast
    have w460386 : (w851471 N q d t : ℝ) * w391680 N q d t * t0 = w391680 N q d t / 2 := by
      rw [mul_comm (w851471 N q d t : ℝ), mul_assoc, mul_comm (w851471 N q d t : ℝ) t0, w198495]; ring
    linarith [w460386, w216720]
  · have w512847 : (∑ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
        (X (w549288.f670928 ρ, i))) ^ (w851471 N q d t * w391680 N q d t) =
        ∑ f : Fin (w851471 N q d t * w391680 N q d t) → Fin d, ∏ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) ×
            Fin d => w907265 N q t + 1)
          (w080701.w702044 p) (X (w549288.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have w759487 : w657268 p N q d t (w907265 N q t + 1) i a P - ∑ f, w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂
        i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
            (w549288.v034202, i)) ^ w391680 N q d t -
          ((∑ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
              (X (w549288.f670928 ρ, i))) ^
            w851471 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                    1) (w080701.w702044 p)
              (X (w549288.w456816, i))) ^ w391680 N q d t) *
          ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1)
              i a) P +
        ∑ f : Fin (w851471 N q d t * w391680 N q d t) → Fin d,
          ((∏ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
            (X (w549288.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                    (w549288.w456816, i)) ^
              w391680 N q d t *
            ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t +
                1) i a) P -
          w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i (ρ₀ f) (fun ρ => (Finset.univ.filter fun k =>
              f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← w512847, w657268, mul_pow, ← pow_mul]
      ring
    rw [w759487]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => w621402 N q d t u hL hS hF σ B w546357 M
        M₀ w403562 j₁ j₂ i
      (ρ₀ f) _ W a P γ (w557112 i (w546357 (ρ₀ f))) hP w528902 hγ w629492 hWs (w150613 f) (w810971 f))
    have hx : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.v034202, i)) ∈
        w271546 p _ (w080701.w702044 p) 1 ((w851471 N q d t : ℝ) + 1) :=
      w688939 (by simp only [Pi.one_apply]; linarith) (w447312 (p := p) (K :=
          w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) 1 _)
    have hs : ∑ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
        p) (X (w549288.f670928 ρ, i)) ∈
        w271546 p _ (w080701.w702044 p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      w688939 (by simp only [Pi.one_apply]; rfl) (w447312 (p := p) (K :=
          w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) 1 _)
    have hy : (∑ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
        (X (w549288.f670928 ρ, i))) ^ w851471 N q d t *
          w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                  (w549288.w456816, i)) ∈
        w271546 p _ (w080701.w702044 p) 1 ((w851471 N q d t : ℝ) + 1) :=
      w688939 (by simp only [Pi.one_apply, mul_one]; rfl)
        (w294710 (w539713 hs (w851471 N q d t)) (w447312 (p := p) (K := w080701.w702044 p)
            (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) 1 (w549288.w456816, i)))
    have h := w923914 (by positivity) hx hy (w017488 N q d t hL i a
        (w744031 hP))
      (w481406 N q d t u σ B w546357 M M₀ w403562 j₁ j₂ i) (w391680 N q d t)
    refine w200781 ?_ h
    nlinarith [w857524, w784540, w528902]
end main

theorem w798526 : w927473 :=
  w738098 w871350 w584595 w382911 w829669
      w167097


end w403962.w560503
