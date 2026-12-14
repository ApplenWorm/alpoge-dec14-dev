import P.M03130
import P.M86628

noncomputable section
namespace w439130.w208215.w714118
open w439130.w469703

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def w407988 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem w846534 (ap : v090508 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem w488957 (f : F) (r : Γ) : w407988 w δ f (δ f) r := by
  simp only [w407988, sub_self, Valuation.map_zero]; exact zero_le'

theorem w280441 {f f' : F} {r r' : Γ} (h : w407988 w δ f f' r) (hr : r ≤ r') : w407988 w δ f f' r' := h.trans hr

theorem w447103 (ap : v090508 2 w δ) {f g f' g' : F} {r : Γ} (h1 : w407988 w δ f f' r) (h2 : w407988 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : w407988 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold w407988; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem w624531 (ap : v090508 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : w407988 w δ f f' r1) (h2 : w407988 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    w407988 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold w407988; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem w876096 (ap : v090508 2 w δ) {f f' : F} {r : Γ} (h1 : w407988 w δ f f' r) (hf : w 2 * w f ≤ r) :
    w407988 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, w846534 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold w407988; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem w134277 (ap : v090508 2 w δ) {f g f' g' : F} {r : Γ} (h1 : w407988 w δ f f' r) (h2 : w407988 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : w407988 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact w447103 ap h1 (w876096 ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem w389470 {f g f' g' : F} {r : Γ} (h : w407988 w δ f f' r) (e : f = g) (e' : f' = g') : w407988 w δ g g' r := by
  subst e e'; exact h

section w483221
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem w957101 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem w369473 : μ ^ 2 ≤ 1 := (w957101 hε hμ).trans hμ
theorem w861179 : w 2 ≤ μ := hε.trans (w957101 hε hμ)

theorem w121300 (ap : v090508 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      w407988 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := w861179 hε hμ
  have f2 := w957101 hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have w057226 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have w542816 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' w057226 w542816).trans (mul_le_of_le_one_left' hμ)
  have w858668 : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ w858668, ?_⟩
  have d1 : w407988 w δ (x - b) (δ x - δ b) (w 2) :=
    w134277 ap (w488957 _ _) (w488957 _ _) (e1 _ hx) (e1 _ hb)
  have d2 : w407988 w δ (x + b) (δ x + δ b) (w 2) :=
    w447103 ap (w488957 _ _) (w488957 _ _) (e1 _ hx) (e1 _ hb)
  have w660834 : ∀ y : F, w y ≤ 1 → w407988 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    w624531 ap (w488957 _ 0) (w488957 _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have w485701 : w407988 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    w447103 ap (w660834 x hx) (w660834 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have w531433 := w624531 ap d2 w485701 (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' w057226 (w542816.trans (w369473 hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right w057226 _)
    (by rw [mul_comm]; exact mul_le_mul_right (w542816.trans f2) _)
  have w644158 := w624531 ap d1 w531433 (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact w858668) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact w389470 w644158 ex.symm (by ring)
end w483221

theorem w773483 (ap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem w979348 (ap : v090508 2 w δ) (w739633 : (2 : F) ≠ 0) {b P P' w237790 w271761 : F} (hb : w b ≤ 1)
    (w858668 : w P ≤ μ ^ 2) (w607072 : w P' ≤ μ ^ 2) (hP : w407988 w δ P w237790 (w 2 * μ ^ 2))
    (hP' : w407988 w δ P' w271761 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (w237790 - w271761) + ((P - P' - 1) * w271761 + P' * ((w237790 - w271761) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * w237790)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := w369473 hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have w853536 : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have w544493 : w407988 w δ (P - P') (w237790 - w271761) (w 2 * μ ^ 2) := w134277 ap hP hP' (e1 w858668) (e1 w607072)
  have w208379 : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le w858668 w607072)
  have w975895 : w407988 w δ (P - P' - 1) ((w237790 - w271761) - δ 1) (w 2) :=
    w134277 ap (w280441 w544493 w853536) (w488957 1 _) (mul_le_of_le_one_right' (w208379.trans one))
      (by rw [Valuation.map_one, mul_one])
  have w178702 : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (w208379.trans one) w.map_one.le)
  have dA : w407988 w δ ((P - P' - 1) * P') ((P - P' - 1) * w271761 + P' * ((w237790 - w271761) - δ 1)) (w 2 * μ ^ 2) :=
    w624531 ap w975895 hP' (mul_le_mul_right ((mul_le_of_le_one_left' w178702).trans w607072) _)
      (mul_le_of_le_one_left' w178702) (by rw [mul_comm]; exact e1 w607072)
  have w660834 : w407988 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    w624531 ap (w488957 _ 0) (w488957 _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have w128421 : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have w886459 := w624531 ap w660834 w660834 (mul_le_of_le_one_right' (mul_le_one' w128421 w128421))
    (mul_le_of_le_one_left' w128421) (mul_le_of_le_one_left' w128421)
  have w485701 : w407988 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := w389470 w886459 (by ring) (by ring)
  have w847333 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have w187344 : w407988 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * w237790) (w 2 * μ ^ 2) :=
    w624531 ap hP w485701 (mul_le_mul_right ((mul_le_of_le_one_right' w847333).trans w858668) _)
      (by rw [mul_comm]; exact e1 w858668) (mul_le_of_le_one_left' w847333)
  have w427540 : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' w178702).trans w607072
  have w490702 : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' w847333).trans w858668
  have w327731 := w447103 ap dA w187344 (e1 w427540) (e1 w490702)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le w427540 w490702)
  have w042402 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have w763091 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [w042402, Valuation.map_neg, w.map_mul]
  have w146772 : w407988 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    w624531 ap (w488957 _ 0) (w488957 _ 0) (by rw [← w.map_mul, w763091])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : w407988 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have w838476 := w624531 ap d2 (w488957 ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have w750049 := w447103 ap w146772 w838476 (le_of_eq (by rw [w763091])) (le_of_eq (by rw [w.map_mul]))
  unfold w407988 at w750049
  rw [key, w846534 ap, zero_sub, Valuation.map_neg] at w750049
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 w739633
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at w750049
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right w750049 _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (w237790 - w271761) + ((P - P' - 1) * w271761 + P' * ((w237790 - w271761) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * w237790)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (w237790 - w271761)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * w271761 + P' * ((w237790 - w271761) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * w237790))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) w327731)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (w208379.trans one)).trans w544493
end core

theorem w165078 (q : ℝ) (n m : ℕ) (h : q * n = m) : w439130.w208215.v836415 q ^ n = (1 / 2) ^ m := by
  rw [w439130.w208215.v836415, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem w762997 (q : ℝ) : 0 < w439130.w208215.v836415 q := Real.rpow_pos_of_pos two_pos _

section star
open w439130.w208215 w439130.w208215.w263372
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem w875916 (ap : v090508 2 w δ) (w739633 : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (w233073 a) ≤ μ) (w860464 : w (w776876 a) ≤ μ) : w (w221971 a ^ 2 / 2 - v674267 δ a) ≤ w 2 * μ ^ 2 := by
  have w734877 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨w858668, w237790⟩ := w121300 hε hμ ap (le 0) (le 1) w860464
  obtain ⟨w607072, w271761⟩ := w121300 hε hμ ap (le 2) w.map_one.le h1
  have core := w979348 hε hμ ap w739633 (le 1) w858668 w607072 w237790 w271761 (by linear_combination w734877)
  have hh' : v674267 δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have w570428 := ne 2
    simp only [w263372.v674267, w263372.f670928, one]
    field_simp
  have w566458 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ w739633
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : w221971 a ^ 2 / 2 - v674267 δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', w221971]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * w734877 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * w566458
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have w850106 : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (w369473 hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' w850106 (w773483 ap)) w607072
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem w394529 {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1))
    (hs : v232698 D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : v836415 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (w233073 a) μ) (w860464 : Le K (a 1) (w776876 a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.w579066 (w221971 a ^ 2 / 2 - v674267 S.δ0 a) ≤ S.w579066 (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have w399631 : ι 2 = (2 : F) := map_ofNat ι 2
  have w739633 : (2 : F) ≠ 0 := by
    rw [← w399631]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.w579066 (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have w285968 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (w762997 _).le hμ 4
    rwa [w165078 _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (w762997 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have w881000 : S.w579066 (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have w792751 : S.w579066 2 ≤ S.w579066 (ι c) ^ 2 := by
      rw [← w399631, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := w875916 S.w121116 w739633 w792751 w881000 hs.w333840.eq hs.one hs.w333840.ne le (h1 _ hw c hc) (w860464 _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, w399631]
  ·
    have w701371 : S.w579066 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← w399631]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.w579066 (w233073 a) ≤ 1 := (S.w579066.map_sub _ _).trans (max_le (le 2) S.w579066.map_one.le)
    have s1' : S.w579066 (w776876 a) ≤ 1 := (S.w579066.map_sub _ _).trans (max_le (le 0) (le 1))
    have := w875916 S.w121116 w739633 w701371 le_rfl hs.w333840.eq hs.one hs.w333840.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, w399631]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section w759487
open w439130.w208215 w439130.w208215.w263372
variable {K : Type} [NormedField K] [Algebra K F]

theorem w682431 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    w263372.m768693 D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 0 2 1 2) = _
  simp only [w263372.w162415, w263372.f670928, w263372.v231836]
  field_simp
  ring

theorem w907698 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    w263372.m768693 D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 2 3 0 3) = _
  simp only [w263372.w162415, w263372.f670928, w263372.v231836]
  field_simp
  ring

theorem w992191 (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    w263372.v674267 δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [w263372.v674267, w263372.f670928]
  field_simp

theorem w631955 {D : Derivation K F F} {a : Fin 4 → F} (hs : w376741.w897359 D a) (δ : F → F) :
    w263372.v674267 δ a * v132842 D a 2 0 = a 1 ^ 7 * w263372.m768693 D δ a 3 / a 3 - a 3 ^ 7 * w263372.m768693 D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have w905775 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [w682431 D δ n, w907698 D δ    n, w992191 δ n, w905775]; simp
  have w265577 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at w265577
  have w421463 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ w421463; linear_combination w265577
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), w682431 D δ n, w907698 D δ n, w992191 δ n, v132842]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end w759487

section w681149
open w439130.w208215 w439130.w208215.w263372
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem w749434 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    w263372.m768693 D δ a i = 4 * a i * ![
      δ (a 1) * v132842 D a 2 3 + δ (a 2) * v132842 D a 3 1 + δ (a 3) * v132842 D a 1 2,
      δ (a 0) * v132842 D a 2 3 + δ (a 2) * v132842 D a 3 0 + δ (a 3) * v132842 D a 0 2,
      δ (a 0) * v132842 D a 3 1 + δ (a 1) * v132842 D a 0 3 + δ (a 3) * v132842 D a 1 0,
      δ (a 0) * v132842 D a 2 1 + δ (a 1) * v132842 D a 0 2 + δ (a 2) * v132842 D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 2 3 1 3) = _
    simp only [w263372.w162415, w263372.f670928, w263372.v231836, v132842]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 2 3 0 3) = _
    simp only [w263372.w162415, w263372.f670928, w263372.v231836, v132842]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 0 1 1 3) = _
    simp only [w263372.w162415, w263372.f670928, w263372.v231836, v132842]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * w263372.w162415 D δ a 0 2 1 2) = _
    simp only [w263372.w162415, w263372.f670928, w263372.v231836, v132842]; field_simp; simp; ring

theorem w277449 {x e1 e2 w694113 p1 p2 w042049 : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w w694113 ≤ r)
    (w087246 : w p1 ≤ s) (w105579 : w p2 ≤ s) (w358612 : w w042049 ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + w694113 * w042049)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 w087246) (t h2 w105579))) (t h3 w358612))

theorem w264436 {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have w265577 := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at w265577
  have w421463 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ w421463; linear_combination w265577

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem w328683 (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (hs : v232698 D a la) (i : Fin 4) :
    S.w579066 (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem w577540 (hs : v232698 D a la) (i j : Fin 4) : v132842 D a i j = ι la * w837989 D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [w837989]; field_simp

theorem w320362 (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (hs : v232698 D a la) (i j : Fin 4) :
    S.w579066 (v132842 D a i j) ≤ S.w579066 (ι la) := by
  rw [w577540 hs, S.w579066.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem w556605 (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (hs : v232698 D a la) (d : S.Dir) :
    S.w579066 (w263372.v674267 (S.δ d) a - w263372.v674267 S.δ0 a) ≤ S.w579066 (ι 8) := by
  have n := hs.w333840.ne
  rw [w992191 _ n, w992191 _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have w905775 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [w905775]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have w224615 := w264436 (D := D) hs.w333840.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * w224615
  rw [e]
  have le := w328683 S hw hs
  have t : ∀ k, S.w579066 (a k ^ 7 * E k) ≤ S.w579066 2 := fun k => by
    rw [S.w579066.map_mul, Valuation.map_pow]
    calc S.w579066 (a k) ^ 7 * S.w579066 (E k) ≤ 1 * S.w579066 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.w579066 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.w579066.map_mul, S.w579066.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.w579066.map_sub _ _).trans (max_le ((S.w579066.map_sub _ _).trans (max_le ((S.w579066.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem w254096 (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (hs : v232698 D a la) (d : S.Dir) (i : Fin 4) :
    S.w579066 (w263372.m768693 D (S.δ d) a i - w263372.m768693 D S.δ0 a i) ≤ S.w579066 (ι (8 * la)) := by
  have n := hs.w333840.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := w328683 S hw hs
  have hE : ∀ k, S.w579066 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.w579066 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := w320362 S hw hs
  rw [w749434 D _ n, w749434 D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.w579066.map_mul,
    S.w579066.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * v132842 D a 2 3 + S.δ d (a 2) * v132842 D a 3 1 + S.δ d (a 3) * v132842 D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * v132842 D a 2 3 + S.δ0 (a 2) * v132842 D a 3 1 + S.δ0 (a 3) * v132842 D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * v132842 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * v132842 D a 1 2) := by
      simp only [v132842]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (w277449 (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * v132842 D a 2 3 + S.δ d (a 2) * v132842 D a 3 0 + S.δ d (a 3) * v132842 D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * v132842 D a 2 3 + S.δ0 (a 2) * v132842 D a 3 0 + S.δ0 (a 3) * v132842 D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * v132842 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * v132842 D a 0 2) := by
      simp only [v132842]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (w277449 (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * v132842 D a 3 1 + S.δ d (a 1) * v132842 D a 0 3 + S.δ d (a 3) * v132842 D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * v132842 D a 3 1 + S.δ0 (a 1) * v132842 D a 0 3 + S.δ0 (a 3) * v132842 D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * v132842 D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * v132842 D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * v132842 D a 1 0) := by
      simp only [v132842]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (w277449 (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * v132842 D a 2 1 + S.δ d (a 1) * v132842 D a 0 2 + S.δ d (a 2) * v132842 D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * v132842 D a 2 1 + S.δ0 (a 1) * v132842 D a 0 2 + S.δ0 (a 2) * v132842 D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * v132842 D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * v132842 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 1 0) := by
      simp only [v132842]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (w277449 (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end w681149

section ring
open w439130.w208215 w439130.w208215.w263372 w439130.w057554
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem w183991 (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : w263372.m768693 D δ a i ∈ R ∧ w263372.v674267 δ a ∈ R := by
  have hep : ∀ i, w263372.f670928 δ a i ∈ R := fun i => by
    rw [w263372.f670928, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, w263372.v231836 D a i ∈ R := fun i => by
    rw [w263372.v231836, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, w263372.w162415 D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * w263372.f670928 δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem w362906 (h : v232698 D a la) (i : Fin 4) : a i ∈ w176095 K (a 1) 1 := fun u hu => by
  have := h.w782589 u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem w280975 (h : v232698 D a la) (i j : Fin 4) : w837989 D a la i j ∈ w176095 K (a 1) 2 := w176095.v964276 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.w333840.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using w362906 h i u hu
  have e : v132842 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [v132842, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem w713740 (hs : v232698 D a la) (δ : F → F) (u : Valuation F Γ) (hu : w877358 K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (w263372.m768693 D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (w263372.m768693 D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.w333840.ne
  have w026888 : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using w362906 hs k u hu
  have w141970 : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (w026888 k)
  have up : ∀ i j, u (v132842 D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [w577540 hs, u.map_mul]; exact mul_le_mul_right (w280975 hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := w176095.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have w894543 : w263372.m768693 D δ a 3 = 4 * a 3 * (δ (a 0) * v132842 D a 2 1 + δ (a 1) * v132842 D a 0 2 + δ (a 2) * v132842 D a 1 0) :=
      w749434 D δ n 3
    rw [w894543]
    refine (w277449 (by rw [hs.one, u.map_one]) (w141970 0) (w141970 1) (w141970 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : w263372.m768693 D δ a 1 = 4 * a 1 * (δ (a 0) * v132842 D a 2 3 + δ (a 2) * v132842 D a 3 0 + δ (a 3) * v132842 D a 0 2) :=
      w749434 D δ n 1
    have e : w263372.m768693 D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * v132842 D a 2 3 + δ (a 2) * v132842 D a 3 0 + δ (a 3) * v132842 D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (w277449 u.map_one.le (w141970 0) (w141970 2) (w141970 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open w439130.w208215 w439130.w208215.w263372
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem w332155 {w : Valuation F Γ} (nm : v468383 K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem w217813 [IsAlgClosed K] (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.w579066 g ≤ S.w579066 (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, w780697⟩ := w996636 h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem v918387 (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem v761359 [IsAlgClosed K] (S : v895175 2 K F D) (hw : S.w579066 ∈ v878938 K (a 1)) (hs : v232698 D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : v836415 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (w233073 a) μ)
    (w860464 : Le K (a 1) (w776876 a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (w253539 w223984 : F) :
    S.w579066 ((ι κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) / ι π -
      a 1 ^ 7 * ((ι κ * w263372.m768693 D S.δ0 a 3 / ι la - w253539) / ι π) -
      (-(ι κ * w263372.m768693 D S.δ0 a 1) / (a 1 * ι la) - w223984) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.w333840.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (w762997 _).le.trans hμ
  have w759487 := w631955 hs.w333840 S.δ0
  have w604826 : w263372.v674267 S.δ0 a * w837989 D a la 0 2 =
      a 1 ^ 7 * w263372.m768693 D S.δ0 a 3 / ι la - w263372.m768693 D S.δ0 a 1 / (a 1 * ι la) := by
    calc w263372.v674267 S.δ0 a * w837989 D a la 0 2 = w263372.v674267 S.δ0 a * v132842 D a 2 0 / ι la := by rw [w837989, mul_div_assoc]
      _ = (a 1 ^ 7 * w263372.m768693 D S.δ0 a 3 / a 3 - a 3 ^ 7 * w263372.m768693 D S.δ0 a 1 / a 1)           / ι la := by rw [w759487]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) / ι π -
      a 1 ^ 7 * ((ι κ * w263372.m768693 D S.δ0 a 3 / ι la - w253539) / ι π) -
      (-(ι κ * w263372.m768693 D S.δ0 a 1) / (a 1 * ι la) - w223984) / ι π =
      ι κ * w837989 D a la 0 2 * (w221971 a ^ 2 / 2 - w263372.v674267 S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * w604826
  rw [e]
  obtain ⟨c1, s1, n1⟩ := w217813 S hw h2 m0 h1
  obtain ⟨c2, s2, w570428⟩ := w217813 S hw h2 m0 w860464
  obtain ⟨w915672, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have w074350 : ‖w915672‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨w905775, l1, w079641, w413218⟩ := v918387 c1 c2
  obtain ⟨c, w166225, w285968, o⟩ := v918387 w905775 w915672
  have w125023 : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases w413218 with rfl | rfl <;> assumption
    · have : v836415 (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (w762997 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [w165078 _ 4 1 (by norm_num), w074350, pow_one]
      exact this ▸ hμ
  have w306810 : ‖c‖ ≤ 1 := w125023.trans hμ1
  have w247127 : S.w579066 (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact w306810); rwa [map_one, Valuation.map_one] at this
  have w399631 : ι 2 = (2 : F) := map_ofNat ι 2
  have w739633 : (2 : F) ≠ 0 := by
    rw [← w399631]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have w792751 : S.w579066 2 ≤ S.w579066 (ι c) ^ 2 := by
    rw [← w399631, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← w074350]
    have a1 : ‖w915672‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) w285968 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) w306810 (by norm_num)
    linarith
  have w537118 : S.w579066 (w233073 a) ≤ S.w579066 (ι c) := s1.trans ((nm _ _).2 (l1.trans w166225))
  have w582664 : S.w579066 (w776876 a) ≤ S.w579066 (ι c) := s2.trans ((nm _ _).2 (w079641.trans w166225))
  have H := w875916 S.w121116 w739633 w792751 w247127 hs.w333840.eq hs.one n (w328683 S hw hs) w537118 w582664
  have w087246 : S.w579066 (w837989 D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.w579066 (ι (κ * (2 * c ^ 2))) < S.w579066 (ι π) := by
    refine w332155 nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w125023 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.w579066.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.w579066.map_mul, S.w579066.map_mul, map_mul, S.w579066.map_mul, map_mul, map_pow, S.w579066.map_mul, S.w579066.map_pow, w399631]
  exact mul_le_mul' (mul_le_of_le_one_right' w087246) H
end lastc

section w346571
open w439130.w208215 w439130.w208215.w263372
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem w889668 (S : v895175 2 K F D) (hs : v232698 D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.w579066 (a i) ≤ W)
    (hp : ∀ i j, S.w579066 (w837989 D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.w579066 (w263372.m768693 D (S.δ d) a 3 - w263372.m768693 D S.δ0 a 3) ≤ S.w579066 (ι (8 * la)) * W ^ 3 ∧
      S.w579066 (w263372.m768693 D (S.δ d) a 1 / a 1 - w263372.m768693 D S.δ0 a 1 / a 1) ≤ S.w579066 (ι (8 * la)) * W ^ 3 := by
  have n := hs.w333840.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.w579066 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.w579066 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.w579066 (v132842 D a i j) ≤ S.w579066 (ι la) * W ^ 2 := fun i j => by
    rw [w577540 hs, S.w579066.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.w579066 4 * (S.w579066 2 * W * (S.w579066 (ι la) * W ^ 2)) = S.w579066 (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.w579066.map_mul, S.w579066.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have w197893 : w263372.m768693 D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * v132842 D a 2 1 + S.δ d (a 1) * v132842 D a 0 2 +
        S.δ d (a 2) * v132842 D a 1 0) := w749434 D _ n 3
    have w324662 : w263372.m768693 D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * v132842 D a 2 1 + S.δ0 (a 1) * v132842 D a 0 2 +
        S.δ0 (a 2) * v132842 D a 1 0) := w749434 D _ n 3
    have e : w263372.m768693 D (S.δ d) a 3 - w263372.m768693 D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * v132842 D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * v132842 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 1 0) := by
      rw [w197893, w324662]; simp only [v132842]; ring
    rw [e, ← fin]
    exact w277449 (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have w381377 : w263372.m768693 D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * v132842 D a 2 3 + S.δ d (a 2) * v132842 D a 3 0 +
        S.δ d (a 3) * v132842 D a 0 2) := w749434 D _ n 1
    have w745251 : w263372.m768693 D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * v132842 D a 2 3 + S.δ0 (a 2) * v132842 D a 3 0 +
        S.δ0 (a 3) * v132842 D a 0 2) := w749434 D _ n 1
    have e : w263372.m768693 D (S.δ d) a 1 / a 1 - w263372.m768693 D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * v132842 D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * v132842 D a 0 2) := by
      rw [w381377, w745251, ← sub_div, div_eq_iff (n 1)]; simp only [v132842]; ring
    rw [e, ← fin]
    exact w277449 S.w579066.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end w346571

end w439130.w208215.w714118
