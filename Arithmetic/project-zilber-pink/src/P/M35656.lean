import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix
open Lie (w059037 Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w280016 (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def w006683 : Prop := w280016 fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def w588692 : Prop := w280016 fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ w427199 m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def w102575 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def w834153 : Prop := w280016 fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ w427199 m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def w565168 {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure w007618 : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  w085426 : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ), w565168 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ), w565168 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def w693383 : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, w007618 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def w873665 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def w006804 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, w873665 c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev w943200 (n : ℕ) (K : Type) [Field K] := Submodule K (w295602 n K)
def w231743 (a : w295602 n K) : Prop := ∀ i, a i ∈ O
def w853093 {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def w697109 (a : w295602 n K) (V : w943200 n K) : Prop := ∀ b ∈ V, w059037 L K a b = 0
def w322339 (V : w943200 n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, w059037 L K a b ∈ I) → (∀ a ∈ I, w697109 L a I) → I = ⊥
def w055914 (β : K) (V : w943200 n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, w231743 O a → x ⬝ᵥ w825663 L K *ᵥ a ∈ O) → w231743 O (β • x)
def v261831 (β : K) (Z 𝔰 : w943200 n K) (e : Fin n → w427199 n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, w853093 O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, w697109 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure w475863 (c : ℕ) (Z 𝔢 U 𝔰 : w943200 n K) : Prop where
  w833695 : w322339 L 𝔢 ∧ w322339 L U ∧ w322339 L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  w067924 : (∀ a ∈ Z, w697109 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, w697109 L a U
  int : Z ≤ Submodule.span K {z ∈ Z | w873665 c (ad L K z)}
  fx : ∀ a, w697109 L a (Z ⊔ 𝔢 ⊔ 𝔰) → w697109 L a U
end
def w136901 (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def w101002 : Prop := ∀ n (L : w148367 n), (w715738 L).Nonempty → w136901 fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : w943200 n K,
  w322339 L 𝔰 → w055914 L O 1 𝔰 → w322339 L U → 𝔰 ≤ U → (∀ a ∈ Z, w697109 L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | w231743 O z ∧ ∃ c, w873665 c (ad L K z)} → (∀ a, w697109 L a (Z ⊔ 𝔰) → w697109 L a U) → w055914 L O 1 U
def w025473 : Prop := ∀ n (L : w148367 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (w715738 L).Nonempty → ∃ c : ℕ,
  w136901 fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : w943200 n K) e (ρ : w295602 n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  w475863 L c₀ Z 𝔢 U 𝔰 → v261831 L O β Z 𝔰 e → w055914 L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (w059037 L K x x') = ⁅ρ x, ρ x'⁆) ∧ (w231743 O x → w853093 O (β • ρ x)) ∧
    ((∀ a ∈ U, w853093 O (ρ a) → (ρ x * ρ a).trace ∈ O) → w853093 O (β • ρ x))) →
  (∀ γ ∈ Γ, w853093 O γ.1.1 ∧ w853093 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, w853093 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, w853093 O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  w055914 L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def w435135 (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def v164908 (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def w938007 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, w435135 g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], w435135 g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, w435135 (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, v164908 (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, w435135 g A ∧ B = A.map j}, v164908 A ≤ m

end w581521.w260135
