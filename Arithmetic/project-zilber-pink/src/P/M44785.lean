module
public import P.M57983
public import P.M74183
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466 w357961.w080701.w063112 w357961.w080701.v724198

def w416953 (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have w976298 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ w976298, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem w666749 {X : w131897 → ZMod (Ω * v)} (hX : w369767 X) :
    w369767 (fun ω => (w416953 Ω v (X ω)).1) ∧ w369767 (fun ω => (w416953 Ω v (X ω)).2) ∧
      Indep (fun ω => (w416953 Ω v (X ω)).1) (fun ω => (w416953 Ω v (X ω)).2) :=
  w250976.mp (w523873 hX (w416953 Ω v))

variable (w : w178017)

theorem w178017.w514084 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type} {Z : w131897 → Γ} (w478534 : Indep E Z) :
    w530770 (w851296 (w.A.res P) Z) (w.v439092 P n a E) = 0 := by
  unfold w178017.v439092
  split_ifs with h
  · rw [← (w.core P).w740514 w478534.2.1, ((w.core P).w870966 _ _).1, w044525]
    have w894767 := w883580.Cone.w005909 (w.sys P h) ha
    exact w145035 w478534 (w894767.w252960 E hE) (w894767.eqv.v062926 hE) (w866599 w478534.2.1)
  · simp

end w883580
