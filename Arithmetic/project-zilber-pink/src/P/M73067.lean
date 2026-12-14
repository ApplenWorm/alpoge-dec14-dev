import P.M21020
import P.M76023

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex MvPolynomial
open w692049 (w277309 w962158 Eqv)
open W (w039537 w748115 v699051 v200799 w134706 v413262)
open w926680 (v782114 w871141)
open E (w870640 w202300 w290982 w424432)
open w234091 (w591806)
variable (S : w911996)
def v208596 (D : w063846) (Γ : Subgroup (w473129 D.n)) (k : ℕ) : Set (w295602 D.n ℝ → ℂ) := {f | w212964 D Γ k f}
def w407988 (D : w063846) (Γ : Subgroup (w473129 D.n)) (U : w508236 D.n) (x : w295602 D.n ℝ) (d : ℕ) : Prop := v593690 (v208596 D Γ) (D.v460018 U x) (D.w457948 U x) d
def w647417 {n : ℕ} {ι : Type} (δ : ι → w427199 n ℚ) : w508236 n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def w399240 : Prop := ∀ D : w063846, (∀ Γ, w265480 (v208596 D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, w512839 D.X θ 𝒯 (v208596 D (D.w499190 M)) k₀) ∧ ∀ α Γ Γ' k f, D.v463352 D α → Γ ≤ D.w499190 1 → Γ' ≤ D.w499190 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, w277309 γ'.1 * α = α * w277309 γ.1) → f ∈ v208596 D Γ k → (fun x => f (w039537 α x) / D.w825404 (w871141 α) x ^ k) ∈ v208596 D Γ' k
def w944365 : Prop := ∀ (D : w063846) Γ Γ' M B Z y₀ (s : Finset (w473129 D.n)), w816164 D Γ M → w816164 D Γ' M → Γ ≤ Γ' → B ⊆ D.X → w669487 (v208596 D (D.w499190 M)) B →
  y₀ ∈ B → w234091.w056596 D M Z → w059429 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ v089970 a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', v089970 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, v594145 (v208596 D Γ' (k + C)) B m → v594145 (v208596 D Γ k) B (s.card * m)
def w226838 : Prop := ∀ (D : w063846) M w r (z : _ → Fin r → ℂ) Δ U x, v200799 D M w z Δ → D.w496948 U x →
  ∃ I : Fin (D.w457948 U x + 1) → Fin r, w151012 (D.v460018 U x) fun y => z y ∘ I
def w782148 : Prop := ∀ (D : w063846) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (w473129 D.n)), v200799 D 3 w z Δ → w816164 D Γ M → D.w496948 U x →
  w407988 D (D.w499190 3) U x d → (∀ γ ∈ D.w499190 3, v089970 γ '' D.v460018 U x = D.v460018 U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  w407988 D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def w711653 : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : w063846) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → w427199 D.n ℚ),
  D.n ≤ n → v200799 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ w962158 N (δ i j) ∧ w039537 (δ i j) (x i) = x i) →
  (Function.Injective fun i => w059429 (D.w499190 M) (D.v460018 (w647417 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.w668408 (w647417 (δ i)) (x i) ∧ w407988 D (D.w499190 M) (w647417 (δ i)) (x i) (d i)
def w432984 : Prop := ∀ (D : w063846) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, v200799 D 3 w z Δ → 0 < M → 3 ∣ M → D.w496948 V y →
  y₁ ∈ D.v460018 (D.w481399 V) y → w407988 D (D.w499190 M) V y₁ d → w407988 D (D.w499190 M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def w119510 : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure w656009 (D : w063846) (a : w295602 D.n ℤ) (Y : ℕ) (G : w427199 D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  w324956 : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.v463352 D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} ∧ ∀ b, ad D.L ℚ (w684624 a) *ᵥ b = 0 → α *ᵥ b = b
def w220970 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : w295602 D.n ℤ) (B : ℕ), w234091.w776185 D x (w684624 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, w656009 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ w825663 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ w962158 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (w684624 a) *ᵥ b = 0)
def w102403 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.w496948 V y → w591806 V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : w295602 D.n ℤ, ∃ x ∈ D.v460018 V y, w290982 D V t x ∧ eval (w684624 t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def w262085 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.w496948 U y → D.v699124 U B → w202300 D U → 0 < M → 3 ∣ M →
  w407988 D (D.w499190 M) (D.w481399 U) y ((B + M + 2) ^ c)
def w238320 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.w668408 U y → D.v699124 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → w407988 D (D.w499190 M) U y ((B + M + 2) ^ c)
def w169845 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → v413262 η ((S.C D).θ 3 y) → D.Hom D α → w962158 N α →
  v413262 ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (w039537 α y))
def w787922 : Prop := ∀ (D : w063846) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.v035323 P c₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def w141138 : Prop := ∀ (D : w063846) (ch : v783488.w122178 D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.v035323 P c₀ y → (S.C D).w231743 k y →
  (S.C D).v489348 k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => w810138.F.v343061 ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def w301010 : Prop := ∀ (D : w063846) (ch : v783488.w122178 D), ∃ c : ℕ, ∀ V y (B : ℕ), D.w496948 V y → w591806 V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.w457948 V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.w457948 V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ w962158 N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      w039537 α y ∈ D.v460018 V y ∧ ρ * ‖ch.cd (w039537 α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def w044606 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η → D.w496948 V y → D.v699124 V B →
  ∃ I : Fin (D.w457948 V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → w962158 N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → w039537 α y ∈ D.v460018 V y → eval ((S.C D).θ 3 (w039537 α y) ∘ I) Φ = 0) → Φ = 0
def w933428 : Prop := ∀ D, v782114 D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.w457948 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
  D.w496948 V y → D.v699124 V B' → D.Hom D δ → w962158 N δ → w407988 D (D.w499190 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, w134706 X (P.coeff μ)) ∧ ∀ x ∈ D.v460018 V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (w039537 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (w810138.F.v343061 ((S.C D).θ 3) i₀ x)
      (w810138.F.v343061 ((S.C D).θ 3) i₁ (w039537 δ x))) (q i)) P = 0
def w557007 : Prop := w911354 fun D _ _ _ θ => ∀ V x δ i₀, D.w496948 V x → D.v463352 D δ → w039537 δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → w234091.w776185 D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.w457948 V x) → _, nhds 0 ≤ (nhdsWithin x (D.v460018 V x)).map
    fun y i => w810138.F.v343061 θ i₀ y (I i) - w810138.F.v343061 θ i₀ (w039537 δ y) (I i)
def w069435 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).w231743 k y → D.v970510 U y → D.v699124 U B → x ∈ D.v460018 (D.w481399 U) y →
  w290982 D (D.w481399 U) t x → |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).w231743 k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).w180751 σ y y u → (S.C D).w180751 σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def w113812 : Prop := w926680.w926431 S → w102403 → w220970 → w711653 → w432984 → w262085
def w109542 : Prop := w926680.w926431 S → w926680.w999565 → w424432 → w102403 → w399240 → w584708 → w238320
def w342621 : Prop := w926680.w926431 S → w926680.w727806 → w169845 S
def w120796 : Prop := w044606 S → w822534 → w169845 S → W.w577144 → w399240 → w933428 S
def w098941 : Prop := w262085 → w220970 → w933428 S → w557007 → w687506 → w766726 → w069435 S → w209483 S
end w581521.w209888
