import P.M16593
import P.M58304
import P.M70019
import P.M19929

set_option autoImplicit false
noncomputable section
namespace w872523
open Matrix
open w810138 (w300491 v460876 w613553 w499241 w040329 w180751 w654877)
open w810138.w645496 (w870640)
open w299695 (w524132)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w603599 : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def w857491 (k R X : ℕ) : ℕ := (X + 2) ^ w299695.E k R

section
variable {ι κ : Type}
abbrev v930430 (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def w293067 (n : ℕ+) (u : Matrix κ ι w603599) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem w170420 (a b : Matrix κ ι ℤ) : v930430 R (a + b) = v930430 R a + v930430 R b := by ext; simp
theorem w896819 (a : Matrix κ ι ℤ) : v930430 R (-a) = -v930430 R a := by ext; simp
theorem w099627 {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : v930430 R (a * b) = v930430 R a * v930430 R b := by
  ext; simp [mul_apply]
end

structure w911996 (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι w603599

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : w911996 Γ ι) (L' : w911996 Γ κ)

def w911996.v078602 : w911996 Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def w911996.pow (μ : Type) [Fintype μ] [DecidableEq μ] : w911996 Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def w911996.v663963 (r : Γ' →* Γ) : w911996 Γ' ι := ⟨L.j, L.ρ.comp r⟩
def w911996.w199037 (c : Γ →* Γ) : w911996 Γ ι := ⟨-L.j, L.ρ.comp c⟩
def w911996.w708695 (j : Matrix ι ι ℝ) : w911996 Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a}
  zero_mem' := by simp [v930430]
  add_mem' h k := ⟨by rw [w170420, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [w170420, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [w896819, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [w896819, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def w310676 (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def w571054 : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, w310676 T δ
def v601406 (χ : Γ → w603599) (L : w911996 Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ v209832 L.j E ∧ ∀ s, (L.ρ s)ᵀ * v930430 w603599 E * L.ρ s = χ s • v930430 w603599 E
def w704041 (χ : Γ → w603599) (L : w911996 Γ ι) : Prop := ∃ E, v601406 χ L E
def w496948 : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * v930430 w603599 a = v930430 w603599 a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def v359527 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : w911996 Γ ι, w571054 L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def v393366 (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * v930430 ℝ b = m • ((v930430 ℝ a)ᵀ * Q)
def v795985 (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, w293067 n (L.ρ s) *ᵥ p ∈ H
def w646443 (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def w614323 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, w646443 n H x →
  ∃ y ∈ Hom L L Δ, w646443 n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def v166931 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ v795985 R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def w623878 (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  v930430 ℝ γ.1 * j₁ = j * v930430 ℝ γ.1 ∧ v209832 j₁ E ∧ w194980 X (w431114 j₁, E)
def v463352 (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, w310676 a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, w310676 a δ
def w434997 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * w293067 n (L.ρ s) = w293067 n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, v930430 (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, v930430 (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, v930430 (ZMod n) u *ᵥ q = N • p
def w841992 (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, v930430 (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, v930430 (ZMod n) u *ᵥ p = p
def w671985 (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * v930430 (ZMod n) u = v930430 (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => w293067 n (L.ρ s)).sum
def v261831 (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, w293067 n (L.ρ (c s)) *ᵥ p = w293067 n (L.ρ s) *ᵥ p) → N • p = 0

def w409063 (k : w870640) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def w996915 {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : w300491 h) (u : v460876 h w603599) : Prop :=
  ∃ u', w180751 σ τ τ u' ∧ ∀ N : ℕ+, w293067 N u = v930430 (ZMod N) (u' N)
def w704268 (k : w870640) (L : w911996 (w409063 k) ι) : Prop := ∃ (h : ℕ) (τ : w300491 h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (w613553 h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ w499241 h ∧ Eᵀ = -E ∧ ∑ i, (v930430 ℚ (φ i))ᵀ * E * v930430 ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, v930430 ℝ (φ i) * -w040329 τ = L.j * v930430 ℝ (φ i)) ∧
    ∀ σ : w409063 k, ∃ u, w996915 σ.1 τ u ∧ ∀ i, v930430 w603599 (φ i) * u = L.ρ σ * v930430 w603599 (φ i)
def w107230 {h : ℕ} (j : Matrix ι ι ℝ) (τ : w300491 h) : Prop := ∃ (a : Matrix (w613553 h) ι ℤ) (b : Matrix ι (w613553 h) ℤ),
  b * a = 1 ∧ v930430 ℝ a * j = -w040329 τ * v930430 ℝ a ∧ v930430 ℝ b * -w040329 τ = j * v930430 ℝ b
def Over {h : ℕ} (k : w870640) (τ : w300491 h) : Prop := τ ∈ w499241 h ∧
  ∀ σ, w810138.w645496.v050344 k σ → ∃ (τ' : w300491 h) (u : _) (γ : w810138.w467740 h), w180751 σ τ τ' u ∧ w810138.v089970 γ.1 τ' = τ
def Core {h : ℕ} (τ : w300491 h) (X : ℕ) : Prop := w810138.v354052 (1 / w810138.N.v040221 h) τ ∧ w230523.v721114 (w810138.w645496.v512875 (w810138.v804134 τ)) X
def w357444 {k : w870640} (c : w409063 k →* w409063 k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := w524132 R ∧ ∀ h' ≤ h, w299695.w927159 (w299695.w499190 h') ≤ R ∧ w810138.N.v040221 h' ≤ R ∧ 4 * h' ≤ R

structure w767388 (k : w870640) (r : w409063 k →* Γ) (χ : Γ → w603599) (L : w911996 Γ ι) : Prop where
  w455305 : w704041 χ L
  w831843 : w496948 L L
  w083164 : w704268 k (L.v663963 r)
structure v296077 {k : w870640} (r : w409063 k →* Γ) (c : w409063 k →* w409063 k) (X : ℕ) : Prop where
  ord : ∀ Δ, v166931 L Δ X
  w375690 : w623878 L.j X
  iso : ∀ Δ, v463352 L L' Δ X
  w718030 : w434997 L L' X
  sub : Sub L X
  w844389 : w841992 L X
  w373349 : w671985 L X
  tor : v261831 (L.v663963 r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], w911996 Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : w911996 Γ ι), P L
def v033979 (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    w911996 Γ ι → w911996 Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : w911996 Γ ι) (L' : w911996 Γ κ), P L L'

end w872523
