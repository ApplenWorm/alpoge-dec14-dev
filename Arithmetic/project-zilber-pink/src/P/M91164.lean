import P.M54556
import P.M28939
import P.M02356
import P.M96277

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w283160 : (j : ℕ) → (Fin j → w300491 (g + r)) → w300491 (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => w228578 (w283160 j (Fin.init p)) (p (Fin.last j))
def sd (T : w300491 (g + r)) : ℕ := w457948 (v804134 T) T
def w014075 (M : ℕ) (S : Set (w300491 (g + r))) : Prop := ∃ 𝔥 T, w668408 𝔥 T ∧ v482476 g ⊥ ≤ 𝔥 ∧ S = w059429 (w457624 g r M) (v460018 𝔥 T)
abbrev w734571 (M : ℕ) (W : Set (w300491 (g + r))) : Prop := F.w989219 (w982834 g r) (F.w357546 (co M)) W
abbrev w293545 (M : ℕ) (W : Set (w300491 (g + r))) : ℕ := F.dim (w982834 g r) (F.w357546 (co M)) W
abbrev w309973 (M : ℕ) (W : Set (w300491 (g + r))) : ℤ := F.w316019 (w982834 g r) (F.w357546 (co M)) (w014075 M) W
abbrev w348806 (M : ℕ) (V W : Set (w300491 (g + r))) : Prop := F.w061664 (w982834 g r) (F.w357546 (co M)) (w014075 M) V W
abbrev v714144 (M : ℕ) (K : Subfield ℂ) (p : w300491 (g + r)) : Set (w300491 (g + r)) := F.v807956 (w982834 g r) (co M) K p
structure w779333 (g M : ℕ) : Prop where
  good : w767388 g M (1 / N.v040221 g) (w102747 g M)
  w573453 : ∀ r (𝔥 : Lie (g + r)) T, w668408 𝔥 T → w734571 M (w059429 (w457624 g r M) (v460018 𝔥 T)) ∧ w293545 M (w059429 (w457624 g r M) (v460018 𝔥 T)) = w457948 𝔥 T ∧
    F.v556251 (w982834 g r) (F.w704162 (co M) F.w340002) (w059429 (w457624 g r M) (v460018 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ w982834 g r, w734571 M (v714144 M K p) ∧ w293545 M (v714144 M K p) = v857391 K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ v714144 M K p → w309973 M W = sd p - w293545 M W
def w464435 (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, w496948 𝔨 T → F.v556251 (w982834 g r) (F.w357546 (co M)) (w059429 (w457624 g r M) (v460018 𝔨 T))
def w325772 : Prop := w638137 → w824166 6 → w977105 7 → ∀ g M, v080436 7 g M → w779333 g M ∧ w464435 g M
def w384032 : Prop := ∀ g r j M, (∃ π : Fin j → w247873 (g * j) (r * j) M → w247873 g r M, ∀ p : Fin j → w300491 (g + r), (∀ i, p i ∈ w982834 g r) →
    w283160 j p ∈ w982834 (g * j) (r * j) ∧ ∀ k, co M (w283160 j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : w247873 g r M → w247873 g r M', ∀ T k, co M T k = co M' T (ι k)
def w625614 : Prop := ∀ g₁ r₁ g r, ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r, ∃ 𝔨, w496948 𝔨 T ∧
  v460018 𝔨 T = {T' | w668408 (v804134 (w228578 s T)) (w228578 s T')} ∧ sd (w228578 s T) = sd s + w457948 𝔨 T
def w335341 : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → w300491 (g + r)), w496948 𝔩 τ₀ → (∀ i, p i ∈ v460018 𝔩 τ₀) →
  sd (w283160 j p) ≤ (g + r) ^ 2 + ∑ i, w457948 (𝔩 ⊓ v804134 (p i)) (p i)
def w585717 : Prop := (∀ g r M M', w779333 g M → w779333 g M' → M ∣ M' → ∀ T ∈ w982834 g r, w854883 F.w340002 (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), w779333 g₁ M → w779333 g M → ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r,
    v857391 K (co M s) + v857391 (w397363 K (co M s)) (co M T) ≤ v857391 K (co M (w228578 s T))
def w687506 : Prop := ∀ g r j M M' (V : Set (w300491 (g + r))) (K : Subfield ℂ) (c₀ : w247873 g r M) (I : Fin (w293545 M V) → w247873 g r M) k
  (p : Fin j → w300491 (g + r)), w779333 g M → w464435 g M → w779333 g M' → (∀ i ≤ j, w779333 (g * i) M') → M ∣ M' → w734571 M V → Countable K →
  IsAlgClosed K → F.v556251 (w982834 g r) (F.w704162 (co M) K) V →
  (∀ 𝔩 τ, w496948 𝔩 τ → V ⊆ w059429 (w457624 g r M) (v460018 𝔩 τ) → k ≤ w457948 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (w293545 M V) => F.v343061 (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (w283160 j p)

def w720778 {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def w678417 (g r M w Z : ℕ) : Set (w300491 (g + r)) := {T ∈ w982834 g r | ∀ c : Fin (w + 2) → w247873 g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ w720778 Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def w923175 (M ω : ℕ) (V : Set (w300491 (g + r))) : Prop :=
  {W | w348806 M V W}.Finite ∧ {W | w348806 M V W}.ncard ≤ ω ∧ ∀ W, w348806 M V W → w992178 (co M) (w293545 M W) ω W
def w851296 : Prop := w133879 → ∀ g M, v080436 9 g M → w779333 g M → ∀ r w R, w863139 g r M R → w ≤ R →
  F.v556251 (w982834 g r) (F.w704162 (co M) F.w340002) (w678417 g r M w R) ∧ w923175 M (E (700 * ((g + r) ^ 2 + 3)) R) (w678417 g r M w R)
def w703694 (g r M R : ℕ) : Prop := ∀ c₀ : w247873 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (w247873 g r M)) ℤ),
  (∀ f ∈ 𝓔, w250134.w418758 f R (2 ^ R) ∧ ∀ T ∈ w982834 g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) (F.v343061 (co M) c₀ T)) f = 0) ∧
  ∀ x : w247873 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) x) f = 0) → w932892 (w102747 g M) x →
    ∃ T ∈ w982834 g r, co M T c₀ ≠ 0 ∧ F.v343061 (co M) c₀ T = x
def w547341 (M D : ℕ) (V : Set (w300491 (g + r))) : Prop := ∃ Θ : MvPolynomial (w247873 g r M) ℂ, w042895 Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, w734571 M W → W ⊆ V → w309973 M W < w309973 M V → ∀ T ∈ W, eval (co M T) Θ = 0
def v665522 (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def w369628 : Prop := ∀ g r j M M' e R ω (V : Set (w300491 (g + r))), w779333 g M → w464435 g M → w779333 g M' → (∀ i ≤ j, w779333 (g * i) M') → M ∣ M' →
  w524132 R → v665522 (Fintype.card (w247873 g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (w247873 g r M) ≤ R →
  Fintype.card (w247873 g r M') ≤ R → Fintype.card (w247873 (g * j) (r * j) M') ≤ R → w703694 g r M' R → R ≤ ω → w734571 M V →
  w992178 (co M) (w293545 M V) e V → (∀ w ≤ E 1 R, F.v556251 (w982834 (g * j) (r * j)) (F.w704162 (co M') F.w340002)
    (w678417 (g * j) (r * j) M' w (E 3 R)) ∧ w923175 M' ω (w678417 (g * j) (r * j) M' w (E 3 R))) → w547341 M (E 6 ω) V
def w980537 : Prop := ∀ g r M b (f : ℕ → ℕ), w779333 g M → w524132 b → Fintype.card (w247873 g r M) ≤ b →
  w992178 (co M) (w293545 M (w982834 g r)) b (w982834 g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (w300491 (g + r))), w734571 M V → w992178 (co M) (w293545 M V) e V → w547341 M (f e) V) →
  ∀ δ V, w981314 (w982834 g r) (co M) Set.univ δ V → w923175 M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def w216983 : Prop := ∀ g M, v080436 9 g M → ∀ r δ V, w981314 (w982834 g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ w923175 M ω V
def w558483 : Prop := (∀ g M, v080436 7 g M → w779333 g M ∧ w464435 g M) → w344132 → w933264 → w133879 → w851296 → w369628 → w980537 → w216983
def w637745 : Prop := w588623 → w638137 → w824166 6 → w676879 6 → w216983 → w255455 ∧ w727788
end w228282.w018871
