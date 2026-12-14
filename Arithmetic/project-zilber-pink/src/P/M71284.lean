module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

def w437900 (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def w367875 (lam μ : ℝ) : ℝ := max μ 0 / lam

def w610601 (t lam μ : ℝ) : ℝ := 2 * w437900 t μ - 1 - 2 * w367875 lam μ

def w258373 (H N' : ℕ) : w131897 → ℤ := fun o => w136914 (v724479 H 0) o + (H : ℤ) * w136914 (v724479 N' 1) o

def w752671 (N' : ℕ) : w131897 → ℤ := fun o => w136914 (v724479 N' 2) o - w136914 (v724479 N' 1) o

def w545922 (H N' : ℕ) : Fin 2 → w131897 → ℤ := ![w258373 H N', w752671 N']

end w883580
