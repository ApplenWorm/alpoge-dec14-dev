import P.M50774

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
open w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w351061 (ht)
open w439130.V.v801307 (specialize v861911 w094033 v810589 v834387 w807485)
open w439130.V.w618655 (v992012 w332159)
open w439130.V.w618655.v477383.w467986 (w241222 w586498 w344077 w249338)
open Fintype (card)

private theorem w923573 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem w631619 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem w282528 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem w297627 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (w694965 : 1 ≤ P ^ E * ρ') (w162930 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have w647901 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have w790002 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (w282528 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have w953708 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have w404670 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ w404670, mul_min_of_nonneg _ _ w404670, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right w790002 w953708.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left w694965 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right w790002 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right w647901 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left w162930 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem w906508 : w068078 := by
  intro levels conclusion scale denominator a G G' hS w729032 merge w215121 input w839683 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn w057238 w694876 w694793 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have w522544 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := w923573 (s := g + a) (by omega)
  obtain ⟨den, cof, num, w105987, w510651, w658450, hpres⟩ :=
    w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (w344077 hcover (by omega))
  obtain ⟨w015617, w249795⟩ : ∃ w015617 : ℕ, w015617 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = w241222 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, w729139, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G w015617 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨w285131, w998494⟩ : ∃ w285131 : ℕ, w285131 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have w378092 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ w729139)
  rw [← w249795, ← hk', ← w998494] at w378092
  have w335495 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have w376869 := w631619 (g + a)
  obtain ⟨ρ', w846097, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ)
    den num v810589.v412643 (.inr (.inr 0)) n k' e w285131 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (w586498 w105987 (by omega)) (fun l => w586498 (w658450 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have w405464 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact w297627 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) w846097 hδ w378092
  have w953708 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G w285131 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have w921895 : (0 : ℝ) < card γ + 3 := by positivity
  have w633376 : (0 : ℝ) < 4 * N + 1 := by positivity
  have w401770 : 0 < ρ := by rw [hρ]; positivity
  have w653026 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have w440662 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ w921895).mp h1
    linarith
  have w013169 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ w633376).mp h1
    linarith
  have w839977 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have w424746 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 w522544.le]
  refine ⟨ρ, w405464, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G w015617) (G w285131) (G' g) N den
    cof num δ C H r ρ ρ' hpres w694793 ?_ hN w049457 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) w839977 (by omega) w424746 w401770 w653026 w440662 w013169⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e w015617 den cof num hn hW hpres (by omega)
      (w344077 hcover (by omega)) (w586498 w105987 (by omega))
      (w586498 w510651 (by omega)) (fun l => w586498 (w658450 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ w513829 hc ht' w370961
    have hcov := w344077 hcover (show g ≤ g + a by omega)
    have w632629 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left w632629 (by linarith)
    have w413845 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this w632629
    rw [hH]
    exact ⟨fun f i => w249338 quot (hcov.2.2.1 f i) hcov.1 hcard w513829 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans w413845) (w370961.trans w413845),
      fun f => w249338 quot (hcov.2.2.2 f) hcov.1 hcard w513829 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans w413845) (w370961.trans w413845)⟩

end w439130.v274497
