import P.M54950

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w357961.w560388
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766 w412563 w056155)
open w439130.E.w999802 (w875686 w023739)

namespace w356724

theorem v468783 {J t : ℝ} {n k : ℕ} (w513829 : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg w513829]) hk) (by norm_num)).trans h

theorem v173848 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem w266498 {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * w349483 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * w349483 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold w349483; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem v050269 {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [v173848 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end w356724

open w356724 in
theorem w969671 (sizes : w247857) {A : v746865} (d : v622112 A) (h : d.w339979 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w090445 (p := p) (A.res p) n η Λ → Prop}
    (w515110 : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : w090445 (p := p) (A.res p) n η Λ, (𝒥.w576916 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : w379801 (p := p) (A.res p) n l η,
        w999802.w875686 S ∧ ∀ (j : Fin n) E, w369767 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.v133105 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t) (w513829 : t ^ (v533259 n * 530) ≤ J)
    (w578199 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : w181769.w370106 d Q n 10 2 (v533259 n) (v533259 n * 530) J t := by
  have hb : 1 ≤ v533259 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ v533259 n - 1 ∧
      w487940 2000 n + 4 ≤ v533259 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ v533259 n * 530 := by
    unfold v533259; omega
  have m₁ : n ≤ w487940 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ w487940 2000 n := le_max_right _ _
  have m₃ : 10 ≤ w487940 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : v080436 := ⟨w487940 2000 n, v533259 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : w181769.w488775 (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : w181769.w488775 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : w181769.w488775 (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := w412563.1 ((w439130.w181769.w537993 n (C₀ := 10) (by omega)).and (w439130.w181769.w580555.and
    (w439130.w181769.w687751 2 1 (w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)))))
  have w023496 : (7 : ℝ) ≤ t := (w056155 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have w764479 : (7 : ℝ) ≤ J :=
    w023496.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans w513829)
  have w463900 : Real.log J ≤ t := by
    have := v468783 (k := 1) (by linarith) hn w578199
    linarith [v173848 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ v533259 n / 2 ≤ l → l ≤ t ^ v533259 n → v080436.v364617 ⟨J, l⟩ := fun l hl hl' => by
    have w462571 : t ^ (v533259 n - 1) ≤ l :=
      calc t ^ (v533259 n - 1) = t ^ (v533259 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (v533259 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ v533259 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, w462571, ?_, w463900⟩
    calc l ^ 530 ≤ (t ^ v533259 n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) w462571) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, v594492 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have w018422 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    w515110 p _ Λ hη w018422 (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (w764479.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' w240261 => ?_⟩
  have w112801 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.w637976 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (v533259 n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := v468783 (k := (j : ℕ) + 1) (by linarith) hj w578199
  have adm : w999802.v732368 n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, w112801⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) w578199 ((j : ℕ) + 1) hj z hz₀ hz' L w240261
  have w032394 := w266498 (show 1 ≤ t by linarith) hdj
  obtain ⟨w757149, w373821, w926297⟩ := hl.mono (w424522 := w485201 ⟨J, l⟩ 5) (e' := w485201 ⟨J, l⟩ 5) w032394 w032394
  refine ⟨y, w757149, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, w373821, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := v050269 (b := v533259 n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [w439130.w181769.v739766, w439130.w181769.v066965, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have w071616 : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) := fun ω ω' hω => by
      simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have := w926297 ⟨p, h₁, h₂⟩ hp E ⟨hE, (w432888 w071616).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [w439130.w181769.w485201, e_t]; linarith)

theorem w199827 : w356724 := fun sizes A d h n J t =>
  w969671 @sizes d h n J t fun p η Λ => w023739 (p := p) (A.res p) n η Λ

end w439130.E.w969710
