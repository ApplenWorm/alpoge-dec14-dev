import P.M82499
import P.M64153
import P.M64896

open w403962 w403962.v050459 w403962.w732699
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain w595962 v531393 w325710

def w293838.w539110 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * v531393.v487260 b n (w385343 b n (w072227 e C b))

namespace w630365

open w293838 (w539110)

def v918386 : Prop := w731238 ∧ ∀ e C, (w313156.w299671 e C → v849713 (w582285 e C) ∧
  v502029 (w026530 e C) ∧ v028199 (w539110 e C) ∧ v954533 (fun T => w344547 T e C) Exists ∧
    v954533 (fun T δ => w174425 T δ e C) ExistsUnique) ∧ (v954533 (fun T => w344547 T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (w582285 e C) ∧ Computable₂ (w026530 e C) ∧
        Computable₂ (w539110 e C))

end w630365
