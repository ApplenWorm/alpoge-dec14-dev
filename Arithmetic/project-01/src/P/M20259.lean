import P.M52385
import P.M88794
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w488775 {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : w300491 g) : Prop := ∀ x : w613553 g → ℝ,
  x ⬝ᵥ w814766 τ' *ᵥ x ≤ κ * (x ⬝ᵥ w814766 τ *ᵥ x) ∧ x ⬝ᵥ w814766 τ *ᵥ x ≤ κ * (x ⬝ᵥ w814766 τ' *ᵥ x)

structure w901829 (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → w541248 g
def w901829.v014755 (a : w901829 g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (w624951 g)
def w901829.map {g' : ℕ} (f : w541248 g → w541248 g') (a : w901829 g) : w901829 g' := ⟨a.c, a.R, f ∘ a.β⟩
def v393366 (a b : w901829 g) : Prop := a.v014755 ∧ b.v014755 ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def w175802 {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def w092135 (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def w717044 (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def w615345 (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def w095070 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def w628036 (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def w953472 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (w095070 h b o').ncard ≤ (w095070 h b o).ncard
def w775528 [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def v074912 (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def w965520 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def w022443 (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def w617739 (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev w539166 {d e : Type} (S : Set (w052118 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ w624951 g
def w080832 {d e : Type} (X : ℝ) (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) : Prop :=
  ∀ w, ∃ T : Finset (v996760 g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, w468274 γ q ∈ T
def v782116 {d e : Type} [Fintype e] (S : Set (w052118 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → v996760 g e) : Prop :=
  AnalyticOnNhd ℂ β v017302 ∧ ∀ u ∈ v017302, (w617739 r y u, β u) ∈ S
def w977758 (β : ℂ → w541248 g) (b : w541248 g) : Prop := b ∈ w624951 g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def w470272 (β : ℂ → w541248 g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : w467740 g, w488775 B (w990159 (w177209 γ (β (y * I))))

def e2 (g : ℕ) : w768082 (g + g) ≃ w768082 g ⊕ w768082 g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def w322391 {R : Type} [Zero R] (a : Bool → v460876 g R) : v460876 (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def w325479 (v : Bool → w541248 g) : w541248 (g + g) :=
  w074208 ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def v602423 (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def w701003 (j : Bool) (v : w541248 (g + g)) : w541248 g := w074208 ((sym v).submatrix (v602423 j) (v602423 j))
def w036615 {d e : Type} (S : Set (w052118 (g + g) d e)) (Γ : Subgroup (w467740 (g + g))) (ρ : Bool → Γ →* w467740 g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = w325479 v) ∧ ∀ γ : Γ, γ.1.1 = w322391 fun j => (ρ j γ).1

def w416691 (γ : w467740 g) : w662671 g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def w411305 {R : Type} [CommRing R] (a : v460876 g R) : w662671 g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def w678029 (y : w662671 g ℤ) : w662671 g ℝ := y.map (Int.cast : ℤ → ℝ)
def w869456 (Λ : Set (w662671 g ℤ)) : Submodule ℝ (w662671 g ℝ) := Submodule.span ℝ (w678029 '' Λ)
def w387423 {R : Type} [CommRing R] (a b : v460876 g R) : Module.End R (w662671 g R) :=
  LinearMap.mulLeft R (w411305 a) - LinearMap.mulRight R (w411305 b)
def Stab (D : Module.End ℝ (w662671 g ℝ)) (Λ : Set (w662671 g ℤ)) : Prop := ∀ y ∈ w869456 Λ, D y ∈ w869456 Λ
def w385141 {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure w889322 {G : Type} [Group G] (ρ : Bool → G →* w467740 g) (𝒯 : Set (Bool → w300491 g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ w499241 g
  w006465 : ∀ γ, ∀ τ ∈ 𝒯, (fun j => v089970 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, w217070 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (w662671 g ℤ)), (∀ γ, ∀ y ∈ Λ, w416691 (ρ j γ) * y * w416691 (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (w387423 (w040329 (τ j) - w040329 (τ' j)) (w040329 (τ i) - w040329 (τ' i))) Λ
  split : ∀ j, ∃ Z : v460876 g ℝ, (∀ γ, w919917 ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (v460876 g ℝ),
    (∀ γ, ∀ x ∈ U, w919917 ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, v645707 (w040329 (τ j) - Z) U
def w419497 {G : Type} [Group G] (α : w467740 g) (ρ : G →* w467740 g) : G →* w467740 g := (MulAut.conj α).toMonoidHom.comp ρ
def v968609 {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def w046834 {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def w261936 (𝔥 : Lie g) (τ : w300491 g) : Prop := w668408 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ v804134 τ
def v721114 (τ : w300491 g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ v970510 𝔫 τ ∧ 𝔫 ≤ v804134 τ ∧ v699124 (𝔫 : Set (v460876 g ℚ)) N ∧ (N : ℝ) ≤ Y
def w864335 {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (w052118 (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, w022443 Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), w261936 𝔥 (sym (w701003 false p.2.1)) ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : w467740 g, w488775 (Real.exp ((X + Z) ^ c₀)) (w990159 (w177209 α (w701003 false p.2.1)))

structure w482298 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (w052118 (g + g) (Option d) e))
    (Γ : Subgroup (w467740 (g + g))) (ρ : Bool → Γ →* w467740 g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → v996760 (g + g) e) (w443008 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ v017302, MvPolynomial.eval (w617739 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  w059037 : ∀ i, v782116 S r y (β i)
  all : ∀ β', v782116 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ v017302, β' u = w468274 γ (β i u)
  w668957 : ∀ u ∈ v017302, ∀ q, (w617739 r y u, q) ∈ S → ∃ β', v782116 S r y β' ∧ β' u = q
  w443008 : ∀ i, 0 < w443008 i ∧ (w443008 i : ℝ) ≤ X ∧ ∀ u ∈ v017302, β i (u + w443008 i) = w468274 (T i).1 (β i u)
  w317477 : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ w238469 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, w977758 (fun u => w701003 j (β i u).1) b
  w560378 : ∀ i j, w470272 (fun u => w701003 j (β i u).1) → ρ j (T i) = 1

def w797647 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (g + g) (Option d) e)) (Γ : Subgroup (w467740 (g + g)))
  (ρ : Bool → Γ →* w467740 g), 2 ≤ X → v074912 X h → MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → w539166 S → IsConnected S →
  w036615 S Γ ρ → (∀ γ ∈ Γ, w217070 4 γ.1 1) → w080832 X S Γ → w864335 c₀ X S →
  ∃ r y n β w443008 T, w482298 (w965520 h) S Γ ρ X r y n β w443008 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : w662671 g ℤ) (K : ℕ) (κ : Fin n → w467740 g),
      w261936 𝔥 (sym (w701003 false s.2.1)) → v547096 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      v721114 (sym (w701003 false s.2.1)) (X ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ i,
          ((∃ b, w977758 (fun u => w701003 false (β i u).1) b ∧ w977758 (fun u => w701003 true (β i u).1) (w177209 (κ i) b)) →
            w701003 true s.2.1 ≠ w177209 (κ i) (w701003 false s.2.1) → ∀ v' : w662671 g ℤ, w046834 K c fun γ : Γ =>
              w385141 l (w416691 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → w046834 K c fun γ : Γ =>
            w385141 l (w411305 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end w810138.w527224
