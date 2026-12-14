module

public import P.M43684
public import P.M60532
import P.M71103

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w282706 {k : ℕ} (D : w904492.v999155 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (w663229 : θ ≤ 1) (w502249 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ w284486 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.w420401 P T₀ ⊞₂ A.w420401 P w284486 = 0)
    (hF : ∀ v, A.w420401 P F₁ ⊞₂ A.w420401 P (F₂ v) = A.w420401 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : w327685 y R) (hx : ∀ v, w327685 (x v) R) {δ : ℝ} (w590547 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.v565840.w625229 (w004295 OnePoint.infty) y R - D.v565840.v201174)
    (h₂ : ∀ v, α₂ ≤ D.v565840.w625229 (w320320 (u v)) (x v) R) (hb : -b ≤ ∑ w, w530770 (D.z w) w284486)
    (hr : w225675 (D.v565840.v892529 (0, 1)) ≤ r) (v : ZMod P) :
    v166931 P D.v565840 v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with w615772
  have w888618 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have w336326 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) w888618.le
  have w199864 : κ * lo = hi := by rw [w615772]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg w590547
  have hr0 : 0 ≤ r := le_trans (w903466.w603083 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, v166931 P D.v565840 w q ≤ κ * v166931 P D.v565840 v' q + o' := by
    intro v'
    set p : w637941 P × w637941 P := (w392221 P v', 1) with w008784
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := w520393 P D.v565840 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have w691000 : w225675 H ≤ r := by
      have w451795 := w426737 P D.v565840 hp hp'
      have h1 : w225675 H ^ 2 = w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
        rw [w560912.w748461, w560912.w748461, hH, w451795]
      have ha := w903466.w603083 H
      have hb' := w903466.w603083 (D.v565840.v892529 (0, 1))
      nlinarith
    have hI := w061832 P D.v565840 hy q hp
    have w743437 := w396432 P D.v565840 (u v') (hx v') hq
    rw [hu v'] at w743437
    have hpos := w330547 P D hp w284486
    have w223934 := w903466.w828581 H (A.w420401 P T₀) (A.w420401 P w284486)
    rw [hT, w903466.w087532] at w223934
    have w547775 := w903466.w828581 H (A.w420401 P F₁) (A.w420401 P (F₂ v'))
    rw [hF v'] at w547775
    have hy1 : |w530770 H (A.w420401 P y) - w530770 H (A.w420401 P (hi • F₁))| ≤ w225675 H * dist (A.w420401 P y) (A.w420401 P (hi • F₁)) :=
      w903466.w366186 _ _ _
    have hx1 : |w530770 H (A.w420401 P (x v')) - w530770 H (A.w420401 P (lo • F₂ v'))| ≤
        w225675 H * dist (A.w420401 P (x v')) (A.w420401 P (lo • F₂ v')) := w903466.w366186 _ _ _
    have hdy : dist (A.w420401 P y) (A.w420401 P (hi • F₁)) ≤ δ := le_trans (w357961.w080701.w586893 P _ _) w590547
    have hdx : dist (A.w420401 P (x v')) (A.w420401 P (lo • F₂ v')) ≤ δ := le_trans (w357961.w080701.w586893 P _ _) (hxd v')
    rw [v746865.w817772, w903466.w659468] at hy1
    rw [v746865.w817772] at hdy
    rw [v746865.w817772, w903466.w659468] at hx1
    rw [v746865.w817772] at hdx
    have hny : w225675 H * dist (A.w420401 P y) (hi • A.w420401 P F₁) ≤ r * δ :=
      mul_le_mul w691000 hdy dist_nonneg hr0
    have hnx : w225675 H * dist (A.w420401 P (x v')) (lo • A.w420401 P (F₂ v')) ≤ r * δ :=
      mul_le_mul w691000 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * w530770 H (A.w420401 P (F₂ v')) ≥ α₂ - v166931 P D.v565840 v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * w530770 H (A.w420401 P (F₂ v')) ≥ κ * (α₂ - v166931 P D.v565840 v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc w336326
      rw [← w199864]; nlinarith [this]
    have hbt : w530770 H (A.w420401 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * w530770 H (A.w420401 P F₁) ≤ (hi : ℝ) * (b - w530770 H (A.w420401 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, w743437, hy2, hny, hc', ha]
  obtain ⟨w356495, -, w159613⟩ := Finset.exists_min_image Finset.univ (fun w => v166931 P D.v565840 w q) Finset.univ_nonempty
  set m := v166931 P D.v565840 w356495 q with hm
  have hm0 : 0 ≤ m := w914768 P D.v565840 w356495 q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, v166931 P D.v565840 w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => w159613 w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have w573381 : v166931 P D.v565840 v q ≤ ∑ w, v166931 P D.v565840 w q :=
    Finset.single_le_sum (fun w _ => w914768 P D.v565840 w q) (Finset.mem_univ v)
  have hk := key w356495
  have w428159 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right w502249 hm0
  set M := max o' 0 with hM
  have w725393 : o' ≤ M := le_max_left _ _
  have w646646 : 0 ≤ M := le_max_right _ _
  have w030011 : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have w022361 : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have w373346 : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end w883580
