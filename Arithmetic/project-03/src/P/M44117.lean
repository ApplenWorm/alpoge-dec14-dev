module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

def w596657 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def w873953 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def w344978 : Prop := w596657 → w873953

variable (G : ℕ → ℕ)

def w803049 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.w889322 g c → E.w889322 g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ w854558 (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def w767259 : Prop :=
  ∀ G G', Lift G G' → w353828 G → w016549 G → w873953 → w803049 G'

def w297465 : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : w198150,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.w889322 b c → E.w889322 b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ w854558 (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.w889322 g c → E.w889322 g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.w889322 (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def w700755 : Prop :=
  w596657 → w344978 → w767259 → w297465 → w862428

end w439130.V.w618655.v074912
