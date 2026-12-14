module
public import P.M93535

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial KaehlerDifferential

def w030795 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (w848201 p x)

def w633427 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (w848201 p x) →
    Function.Bijective (w848201 p fun j => algebraMap E L (x j))

def w199270 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), w938834 k x →
    Function.Bijective (w848201 p x)

def w269207 : Prop := w030795 → w633427 → w199270

def w996365 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def w829933 : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def w831011 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    w938834 k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def w320767 : Prop := w996365 → w829933 → w831011

def w808623 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def w807760 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), w938834 k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def w488545 : Prop := w199270 → w831011 → w807760

def w972897 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), w938834 k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], w138130 k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def w046377 : Prop :=
  w199270 → w831011 → w808623 → w972897

def w373339 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    w508274 p k F 0 = v545052 k (v579139 p k F)

def w498143 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (w508274 p k F 1) = v545052 k (pderiv j (v579139 p k F)) ^ p

def w528181 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    w666383 p k j (w508274 p k F 1) =
      -(w508274 p k F 0) ^ (p - 1) * pderiv (j, 0) (w508274 p k F 0)

def w236534 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    w807819 p k ξ G →
    Function.Injective (w402329 p k ξ G) ∧
    LinearMap.range (w402329 p k ξ G) = LinearMap.ker (w501595 p k ξ G) ∧
    Function.Surjective (w501595 p k ξ G) ∧
    Module.finrank K (w126615 p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ w126615 p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        w501595 p k ξ G (w939343 p k ξ G F) = φ (D k K (w492717 p k ξ F))

def w729450 : Prop := w498143 → w236534

def w219302 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    w807819 p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (w492717 p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (w492717 p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (w402329 p k ξ G 1) (fun j => w939343 p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (w402329 p k ξ G 1) (fun j => w939343 p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (w492717 p k ξ F) = ∑ j, c j • D k K (w492717 p k ξ (F' j)) →
        w939343 p k ξ G F - ∑ j, c j ^ p • w939343 p k ξ G (F' j) ∈ LinearMap.range (w402329 p k ξ G)

def w339330 : Prop := w236534 → w219302

def w187872 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    w923529 p k ξ (w125750 p k ξ F) =
      (-(w492717 p k ξ F ^ (p - 1) • D k K (w492717 p k ξ F)), 0)

def w358904 : Prop :=
  w373339 → w498143 → w528181 → w187872

def w137777 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), w138130 k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (w923529 p k ξ (∑ i, u i ^ p • w125750 p k ξ (V i))).2 = 0 ∧
      C (w923529 p k ξ (∑ i, u i ^ p • w125750 p k ξ (V i))).1 =
        -∑ i, u i • D k K (w492717 p k ξ (V i))

def w132199 : Prop := w187872 → w137777

def w821932 : Prop :=
  w807760 ∧ w972897 ∧ w373339 ∧ w498143 ∧
    w528181 ∧ w236534 ∧ w219302 ∧ w187872 ∧ w137777

end w439130.w611278
