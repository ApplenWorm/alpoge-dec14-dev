module

public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481

open w351061 NumberField Height MvPolynomial Module

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨w795580.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (w331226 hG n).le) hij b

private theorem w034647 {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := w331226 hG b
  have w075897 := w331226 hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans w075897.le
  have w048693 : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (w496146 hG (by norm_num) b).trans        (hG' b)

theorem w250979 : w315431 := by
  intro w875129 G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v w573381
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with w619423 | w740289
  · by_cases w677666 : w899219 g x v
    · have w633919 : G g ≤ G' g := (w496146 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (w211533 w633919 (hN g σ ν ρ hcard hρ F x v w573381 w677666 w619423))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => w677666 ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ w300917 G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have w083319 (I : σ → σ ⊕ ν) :
      logHeight₁ (w015344 x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ w573381).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have w725415 : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have w083233 : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      w300917 G' g d := by exact_mod_cast w034647 hL w725415
  push_cast at w083233
  have w167635 : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc w449595 (w015344 x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (w015344 x v I) := w875129 F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => w083319 I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ w300917 G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end w439130.V.w618655.w798481
