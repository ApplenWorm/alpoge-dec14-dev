import P.M08948
import P.M16108
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w905812 (lam : ℝ) (w : w541248 (g + r)) : w300491 (g + r) := sym w + v394629 g (-((lam : ℂ) * I) • (1 : w300491 r))
structure w431217 {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* w467740 (g + r)) (π : Γ →* w467740 g) (𝒯 : Set (w300491 (g + r))) (A : Set Γ)
    (a : w901829 (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ w982834 g r
  w462907 : ∀ γ, w419489 (ρ γ) ∧ (π γ).1 = w769232 (ρ γ).1
  w006465 : ∀ γ, ∀ T ∈ 𝒯, v089970 (ρ γ).1 T ∈ 𝒯
  pure : w889322 (fun _ => π) ((fun T _ => v918804 T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (v460876 (g + r) ℚ), (∀ x ∈ U, w155687 x ∧ ∀ γ, v886128 (ρ γ).1 * x * v886128 (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (w779923 T - w779923 T') * toC x - toC x * (w779923 T - w779923 T') ∈ w821985 ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.v014755 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, w175802 v393366 k a (a.map (w177209 (ρ γ)))
  w596958 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → w905812 lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, w117227 (w902915 ⊥ (w905812 lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def w049437 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : w467740 (g + r)),
  w431217 c₀ ρ π 𝒯 A a lam Y → w419489 δ → w488775 (Real.exp Y) (w990159 (w177209 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ w117227 (w902915 ⊥ T) N ∧ w591806 (w902915 ⊥ (v089970 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, w228282.w668408 (w902915 ⊥ T) P

def w583561 : Prop := ∀ g r, ∀ T ∈ w982834 g r, w228282.w668408 (w902915 ⊥ T) T ∧ w228282.v460018 (w902915 ⊥ T) T ⊆ w228282.v460018 (w240665 ⊥ T) T ∧
  (∀ A, w155687 A → A ∈ (w902915 ⊥ T).normalizer → A ∈ w902915 ⊥ T) ∧
  ∀ γ : w467740 (g + r), w419489 γ → w810138.w773707 (v886128 γ.1) (w902915 ⊥ T) (w902915 ⊥ (v089970 γ.1 T))
def w101995 (B : ℝ) (T : w300491 (g + r)) : Prop := w488775 B (w040329 (v918804 T)) ∧ w488775 B (w340883 T) ∧ w488775 B (w833695 T)
def w675701 : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ w624951 (g + r), w905812 lam w ∈ w982834 g r ∧
  (∀ γ : w467740 (g + r), w419489 γ → w905812 lam (w177209 γ w) = v089970 γ.1 (w905812 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → w488775 B (w990159 w) → w488775 (B ^ c) (w905812 lam w) ∧ w101995 (B ^ c) (w905812 lam w)
def w506671 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ w982834 g r, ∀ (γ : w467740 (g + r)) (B : ℝ), 2 ≤ B → w101995 B T → w419489 γ →
  w869835 c (v089970 γ.1 T) → w488775 (B ^ e) γ.1 ∧ w488775 (B ^ e) γ⁻¹.1
def w733864 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def w420888 (N q : ℕ) (v₀ : w228282.w772616 g r ℤ) (s₀ : w599178 r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ w279396 𝔥 B L ∧
  w810138.w773707 (v453658 1 (w733864 q v₀) (w733864 q s₀)) (mk true 𝔥 B L) 𝔮 ∧ w591806 𝔥.toSubmodule N ∧ w591806 B N ∧ w591806 L N
def w568173 : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), w420888 N q v₀ s₀ 𝔥 B L 𝔮 →
    w591806 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : w467740 (g + r)) (𝔮 w271382 : Lie (g + r)), w488775 N γ.1 → w488775 N γ⁻¹.1 →
    w810138.w773707 (v886128 γ.1) 𝔮 w271382 → w591806 w271382.toSubmodule N → w591806 𝔮.toSubmodule ((N + 2) ^ e)
def v780494 {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def w008321 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, w591806 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, w591806 U N → x ∉ U → ∃ l : Matrix m n ℤ, w488775 ((N + 2) ^ e) l ∧ v780494 l x ≠ 0 ∧
    ∀ y ∈ U, v780494 l y = 0
def v644959 {R : Type} [CommRing R] (P : Fin r → Fin r → v460876 g R) (x : w228282.w772616 g r R) : w228282.w772616 g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def w786714 : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) τ (X : ℝ), 2 ≤ X → w810138.w668408 𝔥 τ →
  w488775 X (w040329 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → v460876 g ℚ, (∀ x, v644959 P x ∈ B) ∧ (∀ x ∈ B, v644959 P x = x) ∧
    ∀ j k, w488775 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def w719271 : Prop := ∀ g (𝒯 : Set (w300491 g)) (γ : w467740 g) (x : v460876 g ℚ), 𝒯.Nonempty → 𝒯 ⊆ w499241 g → w217070 4 γ.1 1 →
  (∀ τ ∈ 𝒯, v089970 γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, w040329 τ * toR x = toR x * w040329 τ) → v886128 γ.1 * x = x * v886128 γ.1

def w529457 (B : ℝ) (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ w488775 B T ∧ w101995 B T
def w932335 (F : w300491 (g + r) → ℂ) : Prop := ∀ T : w541248 (g + r) → w300491 (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def w929671 (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : w300491 (g + r)) : Prop := w529457 B T₁ ∧ ∀ (F : w300491 (g + r) → ℂ) (M : ℝ), w932335 F →
  (∀ T, w529457 B T → ‖F T‖ ≤ M) → (∀ T, w228282.w668408 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def w855555 : Prop := ∀ g r (b : w228282.w772616 g r ℚ) (c : w599178 r ℚ) 𝔥 B L 𝔮, c.IsSymm → w279396 𝔥 B L → w810138.w773707 (v453658 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ w982834 g r, w228282.w668408 𝔮 T ↔ w810138.w668408 𝔥 (v918804 T) ∧ w340883 T - w343542 b ∈ w821985 ℝ B ∧
    w833695 T - v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T)) ∈ w821985 ℂ L
def v739701 : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) (π : Γ →* w467740 g) (𝒯 : Set (Bool → w300491 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, w889322 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  w810138.w527224.w681938 π A B → w591806 𝔥.toSubmodule N → (∀ T, w228282.w668408 𝔮 T → w810138.w668408 𝔥 (v918804 T)) → w228282.w668408 𝔮 T₀ → (fun _ => v918804 T₀) ∈ 𝒯 →
  w529457 B T₀ → (∀ γ, v918804 (v089970 (ρ γ).1 T₀) = v089970 (π γ).1 (v918804 T₀)) → (∀ γ, v968609 A c γ → w929671 𝔮 B ε (v089970 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, w810138.w668408 𝔥 (τ false)
def w171972 : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : w467740 (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  w420888 N q v₀ s₀ 𝔥 U L 𝔮 → w228282.w668408 𝔮 T₀ → w419489 γ → w929671 𝔮 B ε (v089970 γ.1 T₀) → w810138.w668408 𝔥 (v918804 (v089970 γ.1 T₀)) →
  (∀ x : v460876 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → v886128 (w769232 γ.1) * x = x * v886128 (w769232 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    w228282.w668408 𝔮 (v089970 γ.1 T₀)
def w445497 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : w467740 (g + r)),
  w431217 c₀ ρ π 𝒯 A a lam Y → w419489 δ → w488775 (Real.exp Y) (w990159 (w177209 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ w905812 lam (a.β t) ∈ 𝒯 ∧
      w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : w467740 (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        w117227 (w902915 ⊥ (w905812 lam (a.β t))) N ∧ w591806 𝔮.toSubmodule N' ∧ w419489 γ ∧ w488775 N' γ.1 ∧ w488775 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, w420888 N' q v₀ s₀ 𝔥 U L (w902915 ⊥ (v089970 γ.1 (v089970 δ.1 (w905812 lam (a.β t)))))
def w806851 : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) π 𝒯 A a (lam Y : ℝ), w431217 c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, w228282.w668408 (w902915 ⊥ T) (v089970 (ρ γ).1 T)) → ∀ P ∈ 𝒯, w228282.w668408 (w902915 ⊥ T) P
end w228282.w642562.w641763
