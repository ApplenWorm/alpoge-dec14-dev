import P.M49271

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField Height MvPolynomial Module w439130.V
open w351061 (ht)
open w439130.V.w618655 (w767388 Lift v992012 w536890 w332159 w747220 w015344)
open Fintype (card)

private theorem w586498 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : v992012 e H) :
    v992012 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, w586498 h hb, hz⟩

private theorem w085218 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem w324033 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w085218 hG) hij b

private theorem v159485 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have w091380 : G g ≤ A := w085218 hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans w091380
  have w728137 : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := w728137
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := w324033 hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem w250979 : w315431 := by
  intro hT hle G G' hL hq w710418 w867565 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (w324033 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, w547274, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have w579870 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := v088870 (G g) F with w954161
  have w417284 : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have w857782 : 1 ≤ T := w417284.trans (w547274 (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) w579870.le
  have w022392 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have w735590 : (0 : ℝ) ≤ d * v088870 (G' g) F :=
    mul_nonneg w579870.le ((Nat.cast_nonneg _).trans (w547274 (G' g)))
  by_cases w573381 : w618655.w899219 g x v
  · by_cases w619423 : T ≤ S
    · exact .inl (w211533 hGG' (w867565 g σ ν ρ hcard hρ F x v htan w573381 w619423))
    · right
      intro a b _ _
      push Not at w619423
      have hquot := (w710418 g σ ν F ρ x v hcard hρ htan).2.2
      have w513829 : ∀ I : σ → σ ⊕ ν, logHeight₁ (w015344 x v I) ≤ d * (G (G g) * (1 + S)) := by
        intro I
        have h := hq (G g) F (σ ⊕ ν) x (w015344 x v I) (hquot I)
        have : logHeight₁ (w015344 x v I) = d * ht (w015344 x v I) := by
          simp only [ht, ← hd]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h w579870.le
      have w596599 := hle F (σ → σ ⊕ ν) σ (w015344 x v) (fun I s => x (I s)) a b
      have w382820 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
        rw [Fintype.card_fun]
        have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
        have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
        exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ v088870 (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (v159485 hL g))
      have w676111 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc w449595 (w015344 x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (w015344 x v I) := w596599
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => w513829 I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * v088870 (G' g) F := mul_le_mul_of_nonneg_left hc w579870.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * v088870 (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        w449595 (w015344 x v) (fun I s => x (I s)) a b) := fun h => w573381 ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end w439130.w906888.w487073.w451509
