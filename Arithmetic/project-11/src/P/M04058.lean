import P.M84950

section

noncomputable section
namespace w403962.w179356.v298554.w615495
open w439130 w439130.V w439130.V.w704960 MvPolynomial Height
open Fintype (card)

theorem w920146 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : w759676.v721114 X b P) :
    w759676.v721114 X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem v022012 (A L : ℕ) (h : A ≤ L) : 2 * (2 ^ 2 ^ L + 2 ^ A) + 2 ≤ 2 ^ 2 ^ (L + 2) := by
  have h1 : 2 ^ A ≤ 2 ^ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.lt_two_pow_self (n := L)).le)
  have h2 : 2 ^ 2 ^ (L + 2) = (2 ^ 2 ^ L) ^ 4 := by
    rw [pow_add, pow_mul]
    norm_num
  have hu : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [h2]
  generalize 2 ^ 2 ^ L = u at h1 hu ⊢
  have h3 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  nlinarith

theorem w878707 (A : ℕ) : A + 1 ≤ 2 ^ (4 * A + 4) :=
  calc A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self (n := A)
    _ ≤ 2 ^ (4 * A + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w718993 (A L : ℕ) : 2 * A + 1 ≤ w456168 A L := by
  unfold w456168 w820376.w552837.w289288
  have hK := w878707 A
  generalize 2 ^ (4 * A + 4) = K at hK ⊢
  have h3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc 2 * A + 1 ≤ 10 ^ 12 * (K + 1) := by omega
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 10 ^ 12 * (K + 1) ^ 3 * 1 * 1 := by ring
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 * 1 * (L + 2 + 1) := Nat.mul_le_mul_left _ (by omega)

theorem w188429 (A L m : ℕ) : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ w456168 A L := by
  have h1 := w718993 A L
  have h2 : w456168 A L ≤ 2 ^ 2 ^ w456168 A L := by
    generalize w456168 A L = n
    exact (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n)).le)
  generalize 2 ^ 2 ^ w456168 A L = N at h2
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  calc 2 * A ^ 2 ≤ 2 * (2 ^ A) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 ^ (2 * A + 1) := by ring
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    _ ≤ (m + 2) ^ N := Nat.pow_le_pow_left (by omega) N

theorem w809259 {A L m X : ℕ} {J : ℝ} (hX : 2 ≤ X)
    (w513829 : ((m + 2) ^ 2 ^ 2 ^ w456168 A L : ℕ) * Real.log X ≤ J) : (A : ℝ) ^ 2 ≤ J := by
  have h1 : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ w456168 A L := w188429 A L m
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h2 := Real.log_two_gt_d9
  generalize (m + 2) ^ 2 ^ 2 ^ w456168 A L = T at h1 w513829
  have w860464 : 2 * (A : ℝ) ^ 2 ≤ T := by exact_mod_cast h1
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have w308160 : (0 : ℝ) ≤ Real.log 2 := by linarith
  nlinarith [mul_le_mul w860464 hl w308160 hT, sq_nonneg (A : ℝ)]

theorem w425495 {A n : ℕ} {J : ℝ} (hA : 1 ≤ A) (w513829 : 1 ≤ J) (hn : n ≤ A + 1) :
    (n : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) ≤
        ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J := by
  have h1 : ((A + 1 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := A)
  have h2 : ((2 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ A from (Nat.pow_le_pow_right (by norm_num) hA : 2 ^ 1 ≤ 2 ^ A))
  have hn' : (n : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hn
  push_cast at h1 h2 ⊢
  have e : (2 : ℝ) ^ (4 * A + 4) = ((2 : ℝ) ^ A) ^ 4 * 16 := by ring
  rw [e]
  generalize (2 : ℝ) ^ A = a at h1 h2 ⊢
  have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (a + 2) * (A * (a * J) + 1) ≤ 2 * a * (2 * a ^ 2 * J) := by
    have : A * (a * J) + 1 ≤ 2 * a ^ 2 * J := by
      have haJ : 0 ≤ a * J := mul_nonneg (by linarith) (by linarith)
      have t1 : (A : ℝ) * (a * J) ≤ a * (a * J) := mul_le_mul_of_nonneg_right (by linarith) haJ
      have t2 : J ≤ a * J := le_mul_of_one_le_left (by linarith) (by linarith)
      have w823203 : a * J ≤ a * (a * J) := le_mul_of_one_le_left haJ (by linarith)
      have w748634 : a * (a * J) = a ^ 2 * J := by ring
      linarith
    have : a + 2 ≤ 2 * a := by linarith
    apply mul_le_mul <;> nlinarith
  calc (n : ℝ) * ((a + 2) * (A * (a * J) + 1)) ≤ a * (2 * a * (2 * a ^ 2 * J)) := by
        apply mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    _ ≤ a ^ 4 * 16 * J := by nlinarith [sq_nonneg a, pow_pos (show (0:ℝ) < a by linarith) 4]

theorem w210937 {s κ m : ℕ} {J : ℝ} (t : Fin s → ℚ) (a : Fin s) (hκ : 1 ≤ κ) (w513829 : 0 ≤ J)
    (ha : t a = 0) :
    w759676.w764877 κ m J t := by
  classical
  refine ⟨X a, X_ne_zero a, ⟨?_, fun d => ?_⟩, by simpa using ha⟩
  · rw [totalDegree_X]; exact hκ
  · rw [MvPolynomial.X, coeff_monomial]
    split_ifs <;> simp [w439130.v023688, w513829]

end w403962.w179356.v298554.w615495

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 MvPolynomial Height
open Fintype (card)

theorem w488778 : w615495 := by
  intro w215121 w464261 mono height w208618
  intro A L m X s ι Φ _ _ e ρ y ξ J hA w748681 hs hX hρ het hξ hy w513829
  classical
  have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) w463900) w513829
  by_cases hz : ∃ a, y (e a) = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inr (w615495.w210937 (y ∘ e) a Nat.one_le_two_pow w632629 ha)
  push_neg at hz
  obtain ⟨v, r, ρ', x, V, f, w573381, hr, hsr, w694965, w083319, hx0, htan, hxe, hf, hP⟩ :=
    w215121 X (2 ^ 2 ^ L) (2 ^ A) s ι Φ e ρ y ξ hX hρ het hξ hz
  by_cases hF : w427015 ξ y v (2 * J)
  · exact Or.inl ⟨v, w573381, hF⟩
  right
  have w616628 : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hA1 : 1 ≤ A := by omega
  have hsq := w615495.w809259 (A := A) (L := L) (m := m) hX w513829
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by exact_mod_cast hA1)) hsq
  have w344415 : (s : ℝ) ^ 2 ≤ J :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ A)) 2) hsq
  have hg := w464261 s {i // aeval y (ξ i) ≠ 0} (fun i => aeval y (ξ i.1))
    (Matrix.of fun a i => w578634 y (v a) (ξ i.1)) (2 * J) (fun i => i.2) hF
  have hxf : x ∘ f = fun i => aeval y (ξ i.1) := funext fun i => (hf i).1
  have w072954 : V.submatrix id f = Matrix.of fun a i => w578634 y (v a) (ξ i.1) := by
    ext a i
    simp [(hf i).2 a]
  have hg' : w820376.w552837.w360535 (x ∘ f) (V.submatrix id f) (2 * J - (s : ℝ) ^ 2) :=
      by
    rw [hxf, w072954]
    exact hg
  have w119982 : w820376.w552837.w360535 x V (J / ((1 : ℕ) : ℝ)) :=
    mono (Fin s) _ _ f x V _ _ (by rw [Nat.cast_one, div_one]; linarith) hg'
  have hb : ∀ l, logHeight₁ (x l) ≤ ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) := by
    intro l
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    refine (height _ ι y P _ hPb hy).trans ?_
    have w788139 : (card ι : ℝ) ≤ A := by exact_mod_cast (by omega : card ι ≤ A)
    have h0 : (0 : ℝ) ≤ 2 ^ A * J := by positivity
    gcongr
  have hsum : ∑ l, logHeight₁ (x l) ≤ ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J :=
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : Fin s ⊕ Fin r,
          ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) :=
          Finset.sum_le_sum fun l _ => hb l
      _ = ((s + r : ℕ) : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) := by simp
      _ ≤ _ := w615495.w425495 hA1 hJ1 (by omega)
  have hrel := w208618 (2 ^ (4 * A + 4)) 1 (L + 2) m one_pos Nat.one_le_two_pow s r X ρ' x V J hs hr
    ((hsr.trans (by omega)).trans (w615495.w878707 A)) hX
    (fun i => ⟨w615495.w920146 (by omega) (w615495.v022012 A L w748681) (w694965 i).1,
        (w694965 i).2⟩)
    w083319 hx0 htan w513829 hsum w119982
  have hxy : (fun i => x (.inl i)) = y ∘ e := funext hxe
  rw [hxy] at hrel
  exact hrel

end w403962.w179356.v298554
