import P.M20675
import P.M71913

namespace w595962

open w242173.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def w071700 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : w529675 ν M) : ℂ := w385834 Ω (v749107 b)

noncomputable def w324956 (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ w040329 a.2)

noncomputable def v761929 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (w529675 ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (v749107 b) a) * w324956 Ω (a + v749107 b) j

noncomputable def v779970 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : w529675 ν N) : ℂ := v761929 N Ω a b none

noncomputable def v466447 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → w529675 ν N) : ℂ :=
  ((v761929 N Ω a).submatrix I id).det

noncomputable def v422919 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • w502884 l

end

def v760179 {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure w644027 (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : w529675 (Fin g) M → L
  w499241 : w421579 Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  w799957 : v760179 i y (w071700 M Ω)

def w202749 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : w644027 g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def w528229 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ w202749 g (M g) (C g)

def v924004 (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, w421579 Ω → ∀ a, v466447 N Ω a ≠ 0

def w355689 (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : w644027 g M L) l w,
  v760179 z.i w (v466447 N z.Ω (v422919 M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def w032815 : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ v924004 g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, w355689 g N M c

def w265983 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ v924004 g (N g) ∧ ∀ M ≠ 0, N g ∣ M → w355689 g (N g) M (c g M)

def w628571 : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (w529675 (Fin g) N) ℂ), w421579 Ω →
  Q.IsHomogeneous k → (∀ a, eval (v779970 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (v779970 N Ω a) (pderiv b Q) * v761929 N Ω a b j = 0

def w028547 : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : w644027 g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, v760179 z.i x (v779970 N z.Ω (v422919 M l)) ∧ logHeight x ≤ logHeight z.y

def w278816 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × w529675 (Fin g) N) ℂ)), w421579 Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => v779970 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => v779970 N Ω (v422919 M (l v.1)) v.2) H ≠ 0

def w161533 (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : w644027 g M L),
  Even N → v924004 g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → w529675 (Fin g) N) (d : ℕ) (ρ : w529675 (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (v779970 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (v779970 N z.Ω a) Q = 0) ∧ ∃ a, eval (v779970 N z.Ω a) (pderiv b Q) ≠ 0

def v633830 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, w313156.w299671 e C → w628571 →
    w028547 → w278816 → w161533 k → ∀ g N c, N ≠ 0 → Even N → v924004 g N →
      w355689 g N (N * (m g N + 1)) c →
        w202749 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def v918386 : Prop := ∀ e C, w313156.w299671 e C →
  (∃ M C', w528229 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ w528229 M C')

end w595962
