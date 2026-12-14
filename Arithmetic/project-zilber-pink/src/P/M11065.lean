module
public import P.M89056
public import P.M23836
public import P.M30227
public import P.M44968

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w178017.w223076.w124723 (w : w178017) {ω : v052466} {q n : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε τ' h : ℝ} (J : w.w223076 ω q n a R B e τ ε) (ha : w849085 n a) (w350689 : ∀ m μ, a m μ ≤ 1)
    (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.w223076 ω q n a R B (e + 4 * w001460 (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ w001460 t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.mean, J.fix,
    fun X hX => w178017.v090508.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine v052466.w953472.mono ω (J.names X hX) le_rfl ?_
  intro P hP w513829 E hE
  have w551961 : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, w636585⟩ := w104564 (m := (P : ℕ) ^ n) hX
  have w081106 : w239044 τ E₀ (w136914 X) := w636585.mono (by push_cast; exact hq P hP)
  have w713276 : v780494 (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.w652197 w081106]
  have hU : ∀ F : w131897 → ZMod ((P : ℕ) ^ n), w369767 F → w369767 fun o (_ : Unit) => F o := fun F hF => by
    have h' := w357961.w080701.w063112.w523873 hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.w016761 P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast w350689 m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.w405995) (hU E₀ w636585.w405995) (by linarith) hτ' (fun _ => w713276)
  have w266278 : ∀ F : Unit → w131897 → ZMod ((P : ℕ) ^ n), w.v896483 P n (fun _ => a) F = w.v439092 P n a (F ()) := by
    intro F
    simp only [w178017.v896483, Finset.univ_unique]
    exact w068635 _ _
  rw [w266278, w266278] at hd
  have hk : w001460 (2 * τ') (n * Real.log P) ≤ w001460 (2 * τ') h := by
    unfold w001460
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.A.w420401 P (J.Y X)) (w.v439092 P n a E)
      ≤ dist (w.A.w420401 P (J.Y X)) (w.v439092 P n a E₀) + dist (w.v439092 P n a E₀) (w.v439092 P n a E) := dist_triangle _ _ _
    _ ≤ e + 4 * w001460 (2 * τ') h := by
      rw [dist_comm (w.v439092 P n a E₀)]
      have := w513829 E₀ w081106
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end w883580
