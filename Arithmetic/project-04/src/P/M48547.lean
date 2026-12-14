import P.M92971
import P.M38102
import P.M88872
import P.M19391
set_option autoImplicit false
open IntermediateField E291425 w744256 w406393 w077334.w618655
open Fintype (card)
open scoped Classical
noncomputable section
namespace w930540

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => w456828.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def w536022 (g : ℕ) (a : w340002) : Prop := w536890 g fun _ : Unit => a
def w036667 (g : ℕ) : IntermediateField ℚ w340002 := adjoin ℚ {a | w536022 g a}
def w117227 {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ w854558 g y u
def w884758 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (s : Set Ω) : IntermediateField w340002 Ω :=
  (algebraicClosure (adjoin w340002 s) Ω).restrictScalars w340002
def v201174 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure v974137 (Ω τ : Type) [Field Ω] [Algebra w340002 Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent w340002 y
  O : ValuationSubring Ω
  w220534 : ∀ c, algebraMap w340002 Ω c ∈ O
  val : Ω → w340002
  spec : ∀ u c, O.valuation (u - algebraMap w340002 Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap w340002 Ω (val (y t))) < 1
  gen : ¬ w536890 G fun t => val (y t)
def w662836 (P : ∀ (Ω τ : Type) [Field Ω] [Algebra w340002 Ω] [Fintype τ] (G : ℕ), v974137 Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra w340002 Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : v974137 Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra w340002 Ω] [Fintype τ] {G : ℕ} (M : v974137 Ω τ G)
def v974137.v753664 (u : Ω) : Prop := M.O.valuation (u - algebraMap w340002 Ω (M.val u)) < 1
def v974137.ht (u : Ω) : ℝ := v154339 (M.val u)
end

end w930540
