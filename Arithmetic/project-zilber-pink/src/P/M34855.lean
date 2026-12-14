import P.M96979
import P.M08948

set_option autoImplicit false
noncomputable section
namespace w581521.w399875
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable {g : w207321} {D : w063846}
structure w901829 (g : w207321) where
  c : ℂ
  R : ℝ
  β : ℂ → w541248 g
def w901829.v014755 (a : w901829 g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def w901829.v481252 (γ : w467740 g) (a : w901829 g) : w901829 g := ⟨a.c, a.R, w177209 γ ∘ a.β⟩
def v393366 (a b : w901829 g) : Prop := a.v014755 ∧ b.v014755 ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def w813854 : Prop := ∃ C : ℕ, ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b o : d → ℂ) (ρ Y : ℝ), w925139 h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → w953472 h b o) → eval o Δ ≠ 0 →
  (w095070 h b o).Finite → (w095070 h b o).Nonempty → w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  w080832 Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : w901829 g) (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | w175802 v393366 k a (a.v481252 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 γ q.1
def w459012 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (w052118 g (Option d) e))
  (Γ : Subgroup (w467740 g)) (X r : ℝ) (y : d → ℂ), w925139 h S Γ → w080832 X S Γ → (∀ u ∈ v017302, eval (w617739 r y u) h ≠ 0) →
  (∀ u ∈ v017302, ∀ q, (w617739 r y u, q) ∈ S → ∃ β, v782116 S r y β ∧ β u = q) ∧
    ∀ β, v782116 S r y β → (∀ β', v782116 S r y β' → ∀ γ ∈ Γ, β' I = w468274 γ (β I) → ∀ u ∈ v017302, β' u = w468274 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ v017302, β (u + m) = w468274 T (β u)
def w231960 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y ∈ D.X, (D.w569409 y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.w499190 3, Eqv D κ (v089970 γ y) (v089970 γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.w499190 3, y' = v089970 γ y → w488775 (B ^ c) γ.1 ∧ w488775 (B ^ c) (γ⁻¹).1
def w747509 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), w385141 4 (T - 1) →
  (∀ n : ℕ, w488775 (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def w660163 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → w295602 D.n ℝ) (T : D.w499190 3), Set.MapsTo β v017302 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) v017302 → 0 < m → w217210 4 T.1.1 1 → (∀ u ∈ v017302, β (u + m) = v089970 T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, w977758 D β b) ∧ (w470272 D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (v089970 T.1 (β I)) ∧
    ∀ b, w977758 D β b → Eqv D ((m + 2) ^ c) (β I) b
def w358812 : Prop := F.w249175 → v783488.w832119 → w607295 → w231960 → w747509 → w660163
def w678029 {n : ℕ} (y : w427199 n ℤ) : w427199 n ℝ := y.map Int.cast
def w869456 {n : ℕ} (Λ : Set (w427199 n ℤ)) : Submodule ℝ (w427199 n ℝ) := Submodule.span ℝ (w678029 '' Λ)
def w387423 (a b : w295602 D.n ℝ) : Module.End ℝ (w427199 D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (w427199 n ℝ)) (Λ : Set (w427199 n ℤ)) : Prop := ∀ y ∈ w869456 Λ, φ y ∈ w869456 Λ
section
variable {G : Type} [Group G]
def v601406 (σ σ' : G →* D.w499190 3) (Λ : Set (w427199 D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure w889322 (ρ : Bool → G →* D.w499190 3) (𝒯 : Set (Bool → w295602 D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => v089970 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, w217210 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, v601406 (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (w387423 (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, v089970 (ρ false γ).1 Z = Z) ∧ ∀ Λ, v601406 (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (w387423 (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.w499190 3) (v : w427199 D.n ℤ) (y : w295602 D.n ℝ) : Prop :=
  ∃ x, (∀ γ, w387423 (v089970 (σ γ).1 x) (v089970 (σ γ).1 x) (w678029 v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def w681938 (σ : G →* D.w499190 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, w488775 B (σ a).1.1 ∧ w488775 B (σ a)⁻¹.1.1
end
def w869194 {d e : Type} (R : w682678 D g) (S : Set (w052118 g d e)) : Set (Bool → w295602 D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def v153280 (R : w682678 D g) (Γ : Subgroup (w467740 g)) (j : Bool) : Γ →* D.w499190 3 := (R.ρ j).comp Γ.subtype
def w328428 : Prop := ∀ (D : w063846) (g : w207321) (R : w682678 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) Γ,
  w925139 h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1) → w889322 (v153280 R Γ) (w869194 R S)
def w049762 : Prop := F.w249175 → F.w311857 → F.w814132 → F.w997614 → F.w171972 → v783488.w832119 → w964983.w615300 → v783488.w369628 → w847444 → w328428
def w630900 (P : ∀ (D : w063846) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.w499190 3) → Set (Bool → w295602 D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : w063846, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, w889322 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def v508713 : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → w427199 n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → w619806 y → 2 ≤ B → (∀ k γ, v968609 A k γ → w488775 (B ^ (k + 1)) (y γ)) →
  ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ φ : w427199 n ℤ →+ w427199 n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ w046834 K c fun γ => φ (y γ) = 0
def w864606 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.w499190 3) (A : Set G) (y : w427199 D.n ℤ) (B : ℝ), 2 ≤ B →
  w488775 B y → w681938 σ A B → w681938 σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, v968609 A k γ → w488775 ((B ^ c) ^ (k + 1)) (o γ) ∧ w681938 σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, v968609 A c (w i)) ∧ LinearIndependent ℝ (fun i => w678029 (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, w678029 (o γ) ∈ w869456 (Set.range (o ∘ w))
def w191386 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U y N v, D.w496948 U y → D.v547096 U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → w488775 (N * B ^ c) v) ∧
  (∀ x, w387423 x x (w678029 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ w729349 a ∈ w398963 U) ∧
  ∀ γ ∈ D.w499190 3, D.v547096 (U.map (w430843 γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def w335065 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → w427199 D.n ℤ) (B : ℝ), D.w496948 U y → D.v547096 U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, w488775 B (x i)) → LinearIndependent ℝ (fun i => w678029 (x i)) → Stab (w387423 y y) (Set.range x) →
  (∀ z ∈ w869456 (Set.range x), Commute z (w678029 v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (w293067 l (x i)) (w293067 l v)) → l ∣ m
def w276189 : Prop := w630900 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.w496948 U (s false) → D.v547096 U N v → (N : ℝ) ≤ B → w681938 (ρ false) A B →
  (w681938 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, w293067 l (ρ true γ * (ρ false γ)⁻¹).1.1 * w293067 l v = v' * w293067 l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, w488775 B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (w293067 l (ρ false (γ * T * γ⁻¹)).1.1) (w293067 l v)) → l ∣ m
def w302907 : Prop := F.w249175 → w231960 → w747509 → w864606 → w335065 → w276189
def w793860 : Prop := w630900 fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), w261936 D U (s false) → D.v547096 U N v →
  Core (ρ false) v (s false) → w261936 D U' (τ false) → D.v699124 U' N' → (N' : ℝ) ≤ B → D.w496948 U' (s false) → v721114 D (s false) (B ^ c)
def w064036 : Prop := F.w249175 → F.w311857 → F.w973823 → F.w814132 → F.w753698 → w191386 → w660895 → w793860
def w368684 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ z : w427199 D.n ℝ, ∃ F : Bool → w427199 D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (w387423 y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (w488775 μ z → ∀ b, w488775 (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, w488775 μ (f b)) → w488775 (B ^ c * μ) (w387423 y y z))
def w811967 : Prop := w630900 fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, w681938 (ρ false) A B → w488775 B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  w387423 (τ false) (τ false) (w678029 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, v968609 A c γ →
    w488775 η (w387423 (v089970 (ρ false γ).1 (τ false)) (v089970 (ρ false γ).1 (τ false)) (w678029 v))) → ∀ τ' ∈ 𝒯, w387423 (τ' false) (τ' false) (w678029 v) = 0
def w186321 : Prop := F.w249175 → w810138.w527224.w699476 → w864606 → w811967
structure w161820 (c₀ : ℕ) (R : w682678 D g) (Γ : Subgroup (w467740 g)) (𝒯 : Set (Bool → w295602 D.n ℝ)) (A : Set Γ) (a : w901829 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  w002935 : w889322 (v153280 R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.v014755 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, w175802 v393366 k a (a.v481252 γ.1)
  w596958 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.w632472 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def w722121 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) k (a : w901829 g), a.v014755 →
  (∀ b, w175802 v393366 k a b → b.v014755 ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (w467740 g)) (A : Set Γ) m γ, (∀ δ ∈ A, w175802 v393366 k a (a.v481252 δ.1)) → v968609 A m γ → w175802 v393366 (m * (k + 1) + 1) a (a.v481252 γ.1)
def w338331 : Prop := w607295 → w231960 → w722121
def w641763 : Prop := ∀ (D : w063846) c₀, ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) Γ 𝒯 A a (Y : ℝ), w161820 c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), w261936 D U (τ false) ∧ D.v699124 U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.w496948 U (τ' false)
def w753555 : Prop := F.w311857 → w810138.w527224.w753229 → w231960 → w722121 → w191386 → w368684 → w811967 → w641763
def w120669 : Prop := F.w249175 → F.w311857 → F.w997614 → v783488.w106873 → w810138.w527224.w380002 → w810138.w527224.w226838 → w607295 → w813854 → w459012 → w231960 → w660163 → w328428 → v508713 → w864606 → w191386 →
  w276189 → w793860 → w722121 → w641763 → w797647
theorem w404545 (ht : w196864) (sz : ∀ S, w621237 S) (w570589 : w209561) (w924829 : F.w311857) (w444202 : w810138.w527224.w248785) (cls : w447711) (s1 : w236753 true) (s2 : w236753 false)
    (w133764 : w199233) (w391106 : w573373) (w482155 : w700457) (w942729 : ∀ S, w084010 S) (S : w911996) (e : v116446 S) : w527224 S :=
  ht S (sz S) (w570589 w924829 w444202 cls s1 s2 S (w133764 w924829 w391106 w482155 S) (w942729 S) e)
end w581521.w399875
