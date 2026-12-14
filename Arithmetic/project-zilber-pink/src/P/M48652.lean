module
public import P.M24752
public import P.M30227
public import P.M58996
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w612694 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem w178017.w487881 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (w350689 : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : w131897 → Δ} (hV : Loc V) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.v439092 P n a (fun ω => E ω + κ (V ω)) ⊞₂ w851296 (w.A.res P) V = w.v439092 P n a E ⊞₂ w851296 (w.A.res P) V := by
  unfold w178017.v439092
  split_ifs with h7
  · rw [← (w.core P).w740514 hV, ← (w.core P).w046540, ← (w.core P).w046540]
    congr 1
    have h := Cone.w465249 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => w350689 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem w178017.w950564 {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : v052466) :
    ω.w953472 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.w420401 P (x ⊞₂ x')) (w.A.w420401 P x ⊞₂ w.A.w420401 P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, w892596⟩ := w.w063073 hx hx' hδ hS hS'
  refine (w892596 ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.w420401 P (x ⊞₂ x')) (w.A.w420401 P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.w429674 P _ _).trans ((w933315 _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.w420401 P y ⊞₂ w.A.w420401 P z) (w.A.w420401 P x ⊞₂ w.A.w420401 P x') ≤ e + e' + 4 * δ := by
    refine (w933315 _ _ _ _).trans ?_
    have := w.w429674 P y x
    have := w.w429674 P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) _
    _ ≤ _ := by linarith

theorem w997887 {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have w966046 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have w437587 : 0 < Λ := lt_of_lt_of_le (pow_pos w966046 20) hΛ
  have w206190 : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ w437587]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right w206190 (by positivity)
      _ = X ^ 20 := by ring
  linarith

end w883580
