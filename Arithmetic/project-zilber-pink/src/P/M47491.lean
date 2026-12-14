module
public import P.M44785
public import P.M87564
public import P.M90820

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w357961.w080701.w063112 w357961.w080701.v724198 w883580.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def w416953 (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : w778835 D (Ω * v) ≃ w778835 D Ω × (D → Fin v) where
  toFun x := (fun j => (w883580.w416953 Ω v (x j)).1, fun j => (w883580.w416953 Ω v (x j)).2)
  invFun p := fun j => (w883580.w416953 Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem w027441 (x : w778835 D (Ω * v)) (j : D) :
    ((w416953 D Ω v x).2 j).val = w847494 Ω x j := rfl

theorem w666749 {X : w131897 → w778835 D (Ω * v)} (hX : w369767 X) :
    w369767 (fun ω => (w416953 D Ω v (X ω)).1) ∧ w369767 (fun ω => (w416953 D Ω v (X ω)).2) ∧
      Indep (fun ω => (w416953 D Ω v (X ω)).1) (fun ω => (w416953 D Ω v (X ω)).2) :=
  w250976.mp (w523873 hX (w416953 D Ω v))

theorem w907262 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : w778835 D (Ω * v)) :
    w136914 b x = w136914 b (w416953 D Ω v x).1 + ∑ c, (((Ω * ((w416953 D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold w136914
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w514084 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type} {Z : w131897 → Γ} (w478534 : Indep E Z) :
    w530770 (w851296 (w.A.res P) Z) (w.v886128.v439092 P n a E) = 0 :=
  w.v886128.w514084 P ha hE w478534

end w178017

end w883580.Field.v690086
