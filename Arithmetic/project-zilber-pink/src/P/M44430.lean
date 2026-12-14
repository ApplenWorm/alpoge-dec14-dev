import P.M20675

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

section
variable {ι σ R F : Type} [CommRing R] [CommRing F] [Algebra R F]

def w011285 {B : Type} [DecidableEq B] (β : ι → B) (G : MvPolynomial ι R) : Prop :=
  ∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

noncomputable def v739766 [Fintype ι] (x w : ι → F) (G : MvPolynomial ι R) : F := ∑ l, w l * aeval x (pderiv l G)

structure v114827 [Fintype ι] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) : Prop where
  zero : ∀ l ∉ range f, aeval x (ρ l) = 0
  unique : ∀ w : ι → F, (∀ s, w (f s) = 0) → (∀ l ∉ range f, v739766 x w (ρ l) = 0) → w = 0

structure v359387 [Fintype ι] [DecidableEq σ] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (v : σ → ι → F) :
    Prop where
  dual : ∀ s t, v s (f t) = if s = t then 1 else 0
  tangent : ∀ s, ∀ l ∉ range f, v739766 x (v s) (ρ l) = 0

def w349835 [Fintype σ] [DecidableEq σ] (v : σ → ι → F) (I : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det

noncomputable def v288850 {Z : Type} (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun i => C (z i)) X) G

def v108763 {Z : Type} {r : ℕ} : Z ⊕ Fin r × ι → Option (Fin r) := Sum.elim (fun _ => none) fun v => some v.1

def v527894 (r k : ℕ) (f : σ → ι) (P : Set (ι → F)) : Prop :=
  ∀ S : Finset (MvPolynomial (Fin r × σ) F), ∑ H ∈ S, H.totalDegree ≤ k → (∀ H ∈ S, H ≠ 0 ∧ w011285 Prod.fst H) →
    ∃ x : Fin r → ι → F, (∀ j, x j ∈ P) ∧ ∀ H ∈ S, eval (fun v => x v.1 (f v.2)) H ≠ 0

noncomputable def w399135 {d : ℕ} [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) (c : (Fin d → Option σ) → R) :
    MvPolynomial ι R := ∑ m, C (c m) * ∏ j, X ((m j).elim b f)

noncomputable def w960936 (d : ℕ) [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) :
    MvPolynomial ((ι × (Fin d → Option σ)) ⊕ ι) ℤ := ∑ m, X (.inl (b, m)) * ∏ j, X (.inr ((m j).elim b f))

end

def v791119 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (v791119 e)^[n + 1] n

end w974679
