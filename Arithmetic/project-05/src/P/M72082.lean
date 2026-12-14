import P.M63982

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module Height w408040.w064542

private theorem w469211 {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (w420116 q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem w853090 {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (w153806 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem w379013 {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem w252921 {q a k N₀ m R h w352859 cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * w352859 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      w352859 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have w054985 : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (w352859 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * w352859 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * w352859 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) w054985.le
  linarith

theorem w375173 : w744216 := by
  intro w694869 w725063 w126958 w876472 w598609 w109318 w422377 w105017 F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ w477165
    w674493 w418712
  have hz : z ≠ 0 := by simpa using w418712.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := w694869 F q s.m (Fin s.N) (w563317 s z y b₀) (w725063 F τ Λ s z q y b₀)
    (w126958 F ι τ Λ ρ s z q y b₀ w477165 w674493 w418712 hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, w180939⟩ := w876472 F τ q z y
  have w477261 := w598609 F q (Fin s.N) (τ × τ) (w563317 s z y b₀) (w352313 z y) s.m N₀ s.pos
    (w725063 F τ Λ s z q y b₀) hl (w180939 w418712) hN₀ a
  obtain ⟨w996693, w829616⟩ := w109318 F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => w153806 (w563317 s z y b₀) (w352313 z y) AB.1 AB.2)
    (fun AB => w853090 (w725063 F τ Λ s z q y b₀) hl AB.1 AB.2) w477261
  have hloc := fun v => w422377 F ι τ v n Λ ρ s z q y b₀ a N₀ w996693 hq hcard hm hW hΛ w477165 w674493 w418712 hb₀
  set R := Fintype.card (w420116 q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := w105017 F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => w544777 Λ z (Fin.cons z y) p.1 p.2) z hL w829616 hb₀ hz (fun v _ => (hloc v).1)
    (fun v w573381 => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v w573381))
  rw [w379013 hq] at key
  change _ ≤ _ * w913095 s.σ + _ * w836256 Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (w469211 hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact w252921 hD hR (by linarith)

end w439130.v861911.w063824
