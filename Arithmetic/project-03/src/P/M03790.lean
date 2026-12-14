import P.M96112
import P.M00167
import P.M09064

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ}

def w825032 (t : Option (w574215 g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def w769181 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (w574215 g)) : ℂ :=
  v902823 Ω a (w825032 t)

noncomputable def w283965 (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (w574215 g) → V (Fin g)) : ℂ :=
  (of fun s t => w769181 Ω (A s) t).det

noncomputable def w855666 (b : w529675 (Fin g) M) : ℂ := ex (w040329 (v749107 b).1 ⬝ᵥ w040329 (v749107 b).2)

@[ext] structure v697191 (g M : ℕ) where
  map : w529675 (Fin g) M → w529675 (Fin g) M
  phase : w529675 (Fin g) M → ℂ
  surjective : Function.Surjective map
  w033751 : ∀ b, phase b ^ (4 * M ^ 2) = 1
  w537560 : ∀ χ, w134742 χ → w134742 (map ∘ χ)

namespace v697191

variable (s : v697191 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) M) : ℂ :=
  s.phase b * w667951 M Ω (s.map b)

noncomputable def v489398 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * w593078 M Ω (s.map ∘ f)) ^ 4

def w891620 (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ w667951 M Ω = c • s.null W ∧
  (fun f => w593078 M Ω f ^ 4) = c ^ (4 * w277345 g) • s.v489398 W

def v223920 : Prop := (∀ Ω, w421579 Ω → ∃ W, w421579 W ∧ s.w891620 Ω W) ∧ ∀ W, w421579 W → ∃ Ω, w421579 Ω ∧ s.w891620 Ω W

end v697191

end w595962
