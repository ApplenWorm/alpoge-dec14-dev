import P.M78262
import P.M62188
import P.M69312
import P.M58217

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w560388
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766 w412563 v327209 w056155)

variable (num : w826989) (zero : w189056) (succ : w893764) (small : w625417)
include num zero succ small

section w057328
variable [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n : ℕ} [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
theorem w267566 (hA : d.w339979 C) (hn : 1 ≤ n) (w789970 : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : w585522 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, w875686 (𝒮 p)) j a c := by
  have w337525 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [w412563.2 fun _ h => h, v327209 ha hc, w439130.w181769.w580555] with s hs m pos 𝒮 w042600 V hV sz
  have e : ((s.w900349 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : v732368 n (9 * n + 5) s := ⟨hn, by omega, w337525, hs⟩
  have low : ∀ p, ∃ (D : v873289 (𝒮 p).W) (L : w057328 D (v066965 s) s.w900349), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact w042600 p
  choose D L link using low
  let T : w302649 (9 * n + 5) 𝒮 := ⟨D, L, fun p => (w481693 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → v559251 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem w247305 (hA : d.w339979 C) (hn : 1 ≤ n) (C₁ : ℝ) [w181769.w488775 C₁] (w789970 : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ j : Fin n,
    ∀ 𝒮 : w439130.w181769.w889322 A n 10 s, (∀ p, w875686 (𝒮 p)) → ∀ z : ℝ, 10 * s.w637976 n 10 ≤ z → z ≤ C₁ * s.J →
      w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (w485201 s 5) (v739766 s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have w641148 : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      w146932 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, w875686 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((w439130.w181769.w441047 hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, w986238, h⟩ := w152685 (𝒢 := fun _ 𝒮 => ∀ p, w875686 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, w382967, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (w267566 num zero succ small hA hn w789970 hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), v327209 (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 w042600 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 w042600 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end w057328

theorem w523809 {A : v746865} (d : v622112 A) {C : ℝ} (h : d.w339979 C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (w544947 : n ≤ m) (w745251 : 10 ≤ m) (w452252 : C₁ ≤ m) (w922812 : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (w740289 : t ^ (b * c) ≤ J) (w463900 : Real.log J ≤ t) :
    w439130.w181769.w370106 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : v080436 := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : w181769.w488775 (n : ℝ) := ⟨Nat.cast_le.2 w544947⟩
  have : w181769.w488775 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 w745251⟩
  have : w181769.w488775 C₁ := ⟨w452252⟩
  have : w181769.w488775 C := ⟨w922812⟩
  have all := w412563.1 ((w247305 num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((w439130.w181769.w537993 n (C₀ := 10) (by omega)).and (w439130.w181769.w580555.and (w439130.w181769.w687751 2 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))))))
  have w023496 : (7 : ℝ) ≤ t := (w056155 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have w513829 : (7 : ℝ) ≤ J :=
    w023496.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans w740289)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → v080436.v364617 ⟨J, l⟩ := fun l hl hl' => by
    have w462571 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, w462571, ?_, w463900⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) w462571) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT w740289 w023496
  have e_t : ∀ s : Sc, v594492 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have w018422 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    w023739 (p := p) (A.res p) n _ Λ hη w018422 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (w513829.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' w240261 => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.w637976 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, w757149, w373821, w926297⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L w240261
  refine ⟨y, w757149, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, w373821, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [w439130.w181769.v739766, w439130.w181769.v066965, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have w578199 : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) := fun ω ω' hω => by
      simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have := w926297 ⟨p, h₁, h₂⟩ hp E ⟨hE, (w432888 w578199).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [w439130.w181769.w485201, e_t]; linarith)

theorem w555647 : w812626 := by
  intro A d h n J t hn hT w513829 w463900
  have m₁ : n ≤ w487940 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ w487940 2000 n := le_max_right _ _
  have H := w523809 num zero succ small d h (C₁ := 2) (b := w885132 n) (c := w102892 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ w487940 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT w513829 w463900
  have e : 10 * ((n + 4) * 10 + 21) ≤ w885132 n * w102892 n :=
    le_trans (by unfold w102892; omega) (Nat.mul_le_mul_right _ (show 2 ≤ w885132 n by unfold w885132; omega))
  rwa [max_eq_left e] at H

end w439130.E.w999802
