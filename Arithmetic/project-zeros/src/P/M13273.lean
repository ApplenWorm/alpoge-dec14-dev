module
public import P.M27275
public import P.M05742
public import P.M44948

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

def w390967 {K : Type} [Field K] {M : w322504.{0} K} (N : ℕ → w816164 M) (p D : ℕ) (t : Kˣ) : ℕ → (v879065 M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * w390967 N p D t j

def w533174 {p : ℕ} [Fact p.Prime] (r : ℕ) (t : v608917 p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * w846005 r (1 : v608917 p) i l else w846005 r (1 : v608917 p) i l

theorem w767189 {K : Type} [Field K] {M M' : w322504.{0} K} {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ)
    (N : ℕ → w816164 M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (w520144 Φ).toMonoidHom (w390967 N p D t j) = w390967 (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [w390967]
  | succ j ih =>
    simp only [w390967, map_mul, map_pow, ih]
    rw [w816164.w383202 (N j) h p D t]

end w920300.w047857.w508392
