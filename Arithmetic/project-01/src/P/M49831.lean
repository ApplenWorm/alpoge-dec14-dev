module
public import P.M06456

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893 NumberField Module w351061
open w439130.w966260.Core (v827334)

def w787351 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (v943885 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (w080701.w702044 p), w094771 I c →
    ∃ Q : v129527 (w080701.w702044 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ w271546 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ w271546 p _ _ 1 k ∧ κ.w042895 𝓜 l D p n c Q R

def w679521 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), w072041 𝓜 I →
    w787351 𝓜 I {κ | κ.v732368 l c W A} l D n k (max k A)

def w116489 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    w072041 𝓜 I → w233324 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → w787351 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
          (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
          d * J ≤ w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b → w739731 e (r * J) t

def w119245 : Prop := w138618 → w664717 →
  (∀ (p : ℕ) [Fact p.Prime], w439130.w966260.w738162.w865998 p (w080701.w702044 p)) → w679521

def w394318 : Prop :=
  v621234.w456965 → w641554 → w124178 → (v861628 fun _ => True) → w116489

def w453236 : Prop := w679521 → w116489 → w711889 → w915604 → w429776 Set.univ

theorem w560809 (w572856 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.w738162.w865998 p (w080701.w702044 p))
    (family : v621234.w456965) (w960936 : w138618) (w650267 : w664717) (cover : w641554)
    (finite : w711889) (sizes : w124178) (values : w839990) (below : w182898) (loc : w486023)
    (height : w037438) (w405995 : w391917) (choice : w458346) (w382262 : w119245)
    (formula : w394318) (gate : w453236) : w266647 := fun product =>
  gate (w382262 w960936 w650267 w572856) (formula family cover sizes product) finite
    (choice sizes values (w405995 below) loc height)

end w439130.V.v756704
