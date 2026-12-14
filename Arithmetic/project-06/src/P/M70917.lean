module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module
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

private theorem v159485 {G G' : ℕ → ℕ} (hL : Lift G G') {g d n : ℕ} (hn : g + d ≤ n) :
    (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ G' n := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G n) with hA
  have hn2 : (n + 2) ^ (n + 2) ≤ G n := hG.2 n
  have w091380 : G n ≤ A := w085218 hG _
  have h4 : 4 ≤ (n + 2) ^ (n + 2) :=
    calc 4 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (n + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hn2.trans w091380
  have hd : d ≤ A := by
    have : n ≤ (n + 2) ^ (n + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    exact le_trans (by omega) (this.trans (hn2.trans w091380))
  have w633919 : G (G g) ≤ A := hG.1 (hG.1 (by omega))
  have w728137 : (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) ^ 4 := w728137
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] n := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] n := w324033 hG (by norm_num) n
    _ ≤ G' n := hG' n

private theorem w474670 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem w250979 : w315431 := by
  intro hle G G' hL hq w710418 w867565 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := ((w324033 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g))
  set L : ℝ := 1 + Real.log |(discr F : ℝ)|
  have w831488 : 1 ≤ L := w474670 F
  set d := finrank ℚ F with hd
  have w579870 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) w579870.le
  have w022392 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases w573381 : w899219 g x v
  · by_cases w619423 : (G (g + d) : ℝ) * L ≤ S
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
      have hc := v159485 (d := d) hL (le_refl (g + d))
      calc w449595 (w015344 x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (w015344 x v I) := w596599
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => w513829 I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * ((1 + G (g + d)) * L))) := by
          gcongr
          nlinarith
        _ = (((g + 1) ^ g * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) * L := by push_cast; ring
        _ ≤ G' (g + d) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + G' (g + d) * L := by linarith
        _ = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + w300917 G' g d * L := rfl
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        w449595 (w015344 x v) (fun I s => x (I s)) a b) := fun h => w573381 ⟨a, b, ha, hb, h⟩
    have hpos : (0 : ℝ) ≤ G' (g + d) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push Not at hnot
    show _ ≤ _ + (G' (g + d) : ℝ) * L
    linarith

end w439130.V.w618655.w798481
