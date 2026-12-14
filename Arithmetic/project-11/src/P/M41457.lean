import P.M23768
import P.M81211

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem w534338 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    w199037 p (fun _ : σ => m + 1) K (X l) ∈ w271546 p (fun _ : σ => m + 1) K ω b := by
  have e : w199037 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [w199037, aeval_X, ← X_pow_eq_monomial]
    simp only [w317477, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine w606670.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (w270500.w221478 (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem w504994 : (1 : v129527 K fun _ : σ => m + 1) ∈ w271546 p
    (fun _ : σ => m + 1) K ω 0 := by
  refine w606670.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [v957260]

private theorem w809261 {Q : v129527 K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ w271546 p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ w271546 p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w504994
  | succ n ih =>
    rw [pow_succ]
    have h := w294710 ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem w923347 {ι : Type} (s : Finset ι) (f : ι → v129527 K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ w271546 p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ w271546 p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact w504994
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem w686382 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    w199037 p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      w271546 p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := w923347 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => w199037 p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact w294710 (w809261 (w534338 _ le_rfl) T)
          (w809261 (w534338 _ le_rfl) κ)
  exact w606670.2 fun x hx => (w606670.1 h x hx).trans hb

section w849280
variable (N q d t u : ℕ)

theorem w626840 : ∀ j, w478309 d (w844545 N q d t) (w041529 N q d t u) j = w048044 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [w478309, w048044, w626840 (j + 1)]
    rfl

theorem w883171 : 1 ≤ w040448 N q d t u := by
  unfold w040448
  exact Nat.one_le_pow _ _ (by omega)

private theorem w983009 (hd : 1 ≤ d) :
    N * (w852908 N q t + w786239 N q) ≤ w493496 N q d t ∧ d * N ≤ w493496 N q d t ∧ 1 ≤ w852908 N q t + w786239 N q := by
  have hs : 1 ≤ w786239 N q := by unfold w786239; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (w852908 N q t + w786239 N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (w852908 N q t + w786239 N q)) =
        2 * d * N ^ 2 * (w852908 N q t + w786239 N q) := by ring
    unfold w493496
    omega
  unfold w493496
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (w852908 N q t + w786239 N q) h1
  omega

theorem w672813 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : w295913 N q d) :
    0 ≤ w414595 N q d t c h' x := by
  obtain ⟨hA, w143579, hls⟩ := w983009 N q d t hd
  have hA' : (N : ℝ) * (w852908 N q t + w786239 N q) ≤ w493496 N q d t := by exact_mod_cast hA
  have w352995 : (d : ℝ) * N ≤ w493496 N q d t := by exact_mod_cast w143579
  have w091296 : (1 : ℝ) ≤ w852908 N q t + w786239 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w595136 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * w121947 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ w852908 N q t := by positivity
  have hs : (0 : ℝ) ≤ w786239 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [w414595]; norm_num
  · simp only [w414595]; positivity
  · simp only [w414595]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * w493496 N q d t := by nlinarith
    linarith
  · simp only [w414595]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (w852908 N q t : ℝ) * ∑ i, c ρ i ≤ w852908 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [w414595]; positivity
  · simp only [w414595]; positivity
  · simp only [w414595]; positivity
  · fin_cases k <;> simp [w414595] <;> positivity

end w849280

theorem w230971 (hR : w411754) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.v356608, i) * X (w295913.a, i) + X (w295913.v356603, i) * X (w295913.v337716, i) - C (M₀ : w080701.w702044 p)) ∈
      w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
        (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) := by
  have h := hR N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (w883171 N q d t u)
  have hx : w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X w295913.v356608 * X w295913.a + X w295913.v356603 * X w295913.v337716 - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem w705753 : w291031 := by
  intro hS hC w821411 hR N q d t u hN hd p _ hp R _ σ B w546357 M M₀ w403562 j₁ j₂ w610183 hj hM w140021 w557112 c h' hc hh
  obtain ⟨h, δ, w035258, hF⟩ := hS N q d t u hN hd p hp R σ B w546357 M M₀ w403562 j₁ j₂ w610183 hj hM w140021 w557112 c
      h' hc hh
  obtain ⟨w058584, hk⟩ := w821411 N q d t u hN hd
  have hwa : w414595 N q d t c h' w295913.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : w414595 N q d t c h' w295913.v337716 = (1 + 1 / (4 * d)) * h' := rfl
  have w259187 : w414595 N q d t c h' w295913.v034202 =
      (2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t := rfl
  have w316762 : w414595 N q d t c h' w295913.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (w295913 N q d) (w291855 N q d) d (w401937 N q t) (w040448 N q d t u)
    (w481135 N q d t u) (w844545 N q d t) (d * (w757562 N q d t + w844545 N q d t))
    (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) w359502 (w414595 N q d t c h')
        (w345651 N q d t u h')
    (w055593 N q d t u) (w041529 N q d t u) w295913.a w295913.v337716 w295913.v356608 w295913.v356603 M₀ (w261256 p N q d t)
    (d * (w757562 N q d t * ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t) +
      w844545 N q d t * N)) h δ hd (by simp [w295913.a, w295913.v337716, w295913.v122109]) w140021
    (w672813 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, w626840]
      exact le_rfl)
    (by rw [w626840]; exact w058584) hk
    (fun i => w230971 hR p N q d t u R σ B w546357 M M₀ w403562 j₁ j₂ i) w035258
    (w686382 _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (w686382 _ _ _ _ _ (by
      simp only [w259187, w316762, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end w403962.w560503.w338905
