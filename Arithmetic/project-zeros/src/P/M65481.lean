module
public import P.M03453
public import P.M82320
import P.M05742
import P.M33010
import P.M00099
import P.M51185

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.v477383 w920300.w047857 w920300.v468098

private theorem w438524 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : v617641, s.v500975 p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [v617641.v500975]⟩

private theorem w763996 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    v617641.v500975 p (some x) ≠ v617641.v500975 p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem w189079 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => v617641.v500975 p (some (w592841 v)) := by
  intro a b hab
  have w387345 : ∀ a b : Fin 3, |w592841 b - w592841 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, w592841 b - w592841 a = 0 → a = b := by decide
  by_contra w713276
  exact w763996 hp (fun h => w713276 (hinj a b h)) (w387345 a b) hab

open Classical in
theorem w599563 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i))).card = 3 ∧
      v173046.w917994 (P : ℕ) (0, 1) = v617641.v500975 (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → v617641, (∀ v, (ℓ v).v500975 (P : ℕ) = v) ∧
        ∀ i, ℓ (v617641.v500975 (P : ℕ) (some (w592841 i))) = some (w592841 i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (w189079 h7)]
    simp
  · simp [v173046.w917994, v617641.v500975]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v)) = u then some (w592841 hu.choose)
      else (w438524 (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (w438524 (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v)) = v617641.v500975 (P : ℕ) (some (w592841 i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, w189079 h7 hex.choose_spec]

open Classical in
theorem w332561 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, w883580.w849085 n (g α))
    {E : w131897 → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (ℓ : OnePoint (ZMod (P : ℕ)) → v617641)
    (hℓ : ∀ i, ℓ (v617641.v500975 (P : ℕ) (some (w592841 i))) = some (w592841 i)) (x : OnePoint (ZMod (P : ℕ))) :
    v812354 (P : ℕ) (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i)))
             (v173046.w726541 (w := w) P n w592841 (fun i => some (w592841 i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      v812354 (P : ℕ) (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i)))
        (fun v => w381257 Finset.univ fun φ =>
          w497057 (w.sys P h7) n ((t * c) • v173046.w040076 ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have w908846 : ∀ φ, w192414 n (v173046.w040076 ρ₀ g φ) := fun φ l => v493898.w925054.w591781 (hg (φ, l)) _
  refine w191077.w996528 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, v617641.v500975 (P : ℕ) (some (w592841 v')) = v617641.v500975 (P : ℕ) (some (w592841 v)) := ⟨v, rfl⟩
  have w144612 : hex.choose = v := w189079 h7 hex.choose_spec
  simp only [v173046.w726541]
  rw [dif_pos hex, hℓ v, w144612]
  unfold v173046.w720366
  rw [dif_pos h7, w883580.w024786]
  congr 1
  funext φ
  exact (w802653 (w.sys P h7) (w908846 φ) (t * c) (w138643.w101682 P n hE φ) _).symm

end w920300.v468098.w210008
