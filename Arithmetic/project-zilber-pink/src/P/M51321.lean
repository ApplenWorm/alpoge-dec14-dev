import P.M61568

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158)

variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
def w053045 (P : w300491 e) (b : w427199 e.s.N e.K) (γ : w427199 D.n (w119390 p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ w476069.G e.H ⊤ e.W.toSubring, IsUnit h ∧ w925180 e.H e.μ h ∧ w704268 P h b) ∧ b.map e.σ = b ∧ γ ∈ w784683 D p 3 ∧
    w773707 e.v.σ P (P.v475459 γ) ∧ ∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ
def w744042 {n : ℕ} {F : Type} [Field F] (g : w427199 n F) : Prop := (minpoly F g).Separable
def w728383 (P : w300491 e) (γ η : w427199 D.n (w119390 p)) (j : w427199 e.s.N e.K) : Prop := v568754 P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def w929975 {n : ℕ} (p : ℕ) (a : w295602 n ℚ) : w295602 n (w119390 p) := fun i _ => (a i : ℚ_[_])
def w280789 (D : w063846) (q : {q : Nat.Primes // q.1 ≠ p}) (η : w427199 D.n (w119390 p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def w291098 {n : ℕ} (N : ℕ) (η : w427199 n (w119390 p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, w929197 1 ((d : w119390 p) • ((N : w119390 p) • η) ^ k) 0
def w006228 : Prop := w632955 fun {_ C _ _} e _ => ∀ y u, w306800.w767388 C e.v y → C.w180751 e.v.σ y y u →
  ∃ E b γ, w977758 u γ ∧ w053045 (⟨y, 1, E⟩ : w300491 e) b γ
def w275580 : Prop := w632955 fun {_ _ p _} e c => ∀ (P : w300491 e) b γ, w053045 P b γ → w146112 P γ ∧
  (∀ η j, v568754 P η j → (∀ η' j', v568754 P η' j' → v568754 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ w476069.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ w728383 P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.w611110, v035323 P (P.v475459 η) → ∃ j, v568754 P η j
def w387906 : Prop := w632955 fun e _ => ∀ (P : w300491 e) b γ, w053045 P b γ → ∀ q, w744042 (γ.map (· q))
def w846528 : Prop := w632955 fun e _ => ∀ (P : w300491 e) b γ, w053045 P b γ → w744042 b ∧ ∀ η j, w728383 P γ η j → w744042 j
def w385834 (D : w063846) (t : w295602 D.n ℤ) (θ : w427199 D.n ℚ) (N : ℕ) : Prop := w933418.w940399 D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (w684624 t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (w684624 t) *ᵥ a = 0
def w635800 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : w295602 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, w385834 D t θ N
def w306342 : Prop := w632955 fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : w300491 e) b γ u, 2 < q.1.1 → w053045 P b γ →
  C.w180751 e.v.σ P.y P.y u → w977758 u γ → w306800.w943200 D q.1.1 P.y → w217210 q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.w611110, v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w280789 D q η) ∧ ∀ t θ N, Nat.Coprime N p → w385834 D t θ N →
    ad D.L ℝ P.y *ᵥ w729349 (w684624 t) = 0 → w306800.w799124 q.1.1 u t → ∃ η ∈ e.w611110, v035323 P (P.v475459 η) ∧ η * γ = γ * η ∧ w280789 D q η ∧
      η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) ∧ w291098 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, w541669 ((q.1.1 * N) ^ j) η
def w804198 : Prop := w225957 fun e _ => ∀ (b : w427199 e.s.N e.K) (s : Finset (w427199 e.s.N e.K)), b ∈ w476069.G e.H ⊤ ⊤ → w744042 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ w476069.G e.H ⊤ e.W.toSubring ∧ w744042 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.v261831 ⊤ ϱ ∧ e.w036862 ϱ b ∧ ∀ j ∈ s, e.w036862 ϱ j
structure v424760 (Y : ℕ → w300491 e → w427199 e.s.N e.K → w300491 e → Prop) (c : ℕ) (Λ : w476069.v574918 e.l) (P : w300491 e) (b : w427199 e.s.N e.K)
    (γ : w427199 D.n (w119390 p)) (ϱ : w427199 e.s.N ℂ) (N f : ℕ) (h₁ : w427199 e.s.N e.K) (Q Z : w300491 e) (Δ : v930162 Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.w698149 Λ e.μ b h₁
  on : Z.a ∈ w784683 D p 3 ∧ ∃ ev g, Δ.w662836 (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, w588642 Z c x h ∧ Lie.v298013 e.H.L h
  fix : ∀ η j, w728383 P γ η j → e.w036862 ϱ j → Eq (Z.v475459 η) (Z.v099498 j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ w692049.w269440 c p ∧ ∀ i, ∃ u u', C.w180751 (e.v.σ ^ (f * i)) Z.y Z.y u ∧ w977758 u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def w637745 : Prop := w632955 fun {_ _ p _} e c => ∀ c₀ Y, w702952 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), w053045 P b γ → e.w698149 Λ e.μ b 1 → e.v261831 Λ ϱ →
  e.w036862 ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, v424760 Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def w865545 : Prop := w632955 fun {D _ p _} e _ => ∀ (Z : w300491 e) c x h η j q, w588642 Z c x h → Lie.v298013 e.H.L h → η ∈ e.w611110 →
  j ∈ w476069.G e.H ⊤ ⊤ → Eq (Z.v475459 η) (Z.v099498 j) →
  w280789 D q η → ∃ 𝔱 δ d, w871026 D 𝔱 Z.y ∧ w036862 D 𝔱 δ ∧ Nat.Coprime d p ∧ w933418.w940399 D D d δ ∧ w342685 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * w933418.v083616 δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.w611110, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ w929975 p a = w929975 p a) ∧
    ∀ ϱ, e.v261831 ⊤ ϱ → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ w476069.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.w036862 ϱ j'

def w341874 (D : w063846) (U : w508236 D.n) (t : w295602 D.n ℤ) (y : w295602 D.n ℝ) : Set (w295602 D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.v460018 U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (v337716 '' (w398963 U : Set (w295602 D.n ℝ)))}
def w714334 (U : w508236 D.n) (t : w295602 D.n ℤ) (Λ : w476069.v574918 e.l) (P : w300491 e) : Prop :=
  P.E.mulVec '' w341874 D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def v893965 (D : w063846) (U : w508236 D.n) (t : w295602 D.n ℤ) (y : w295602 D.n ℝ) : Prop := D.w668408 U y ∧ w684624 t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (w684624 t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def w461908 (S : w911996) : Prop := ∀ D, Top.w976102 D → Lie.v114827 D.L → ∀ (g : w837581 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).w231743 k y →
  (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D (S.C D) p), e.tow837581 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → w306800.w767388 (S.C D) e.v y ∧ ∀ (P : w300491 e) b γ, P.y = y → w053045 P b γ →
        ∃ E b' Λ, w053045 (⟨y, 1, E⟩ : w300491 e) b' γ ∧ w714334 U t Λ (⟨y, 1, E⟩ : w300491 e)
def w889346 : Prop := w632955 fun {D _ p _} e _ => ∀ U t Λ (P : w300491 e) b γ η j ϱ, v893965 D U t P.y → w714334 U t Λ P → w053045 P b γ → w728383 P γ η j →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → (∀ a ∈ U, η *ᵥ w929975 p a ∈ Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))) →
  e.v261831 ⊤ ϱ → e.w036862 ϱ b → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) ∧ ∃ w457498, e.v261831 Λ w457498 ∧ ∀ g, e.w036862 ϱ g → e.w036862 w457498 g
def w448691 (C : D.v410370) (v : w793557 p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.w387038 3 k fun y => C.θ 3 y i) ∧ ∀ α, w933418.w940399 D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, w692049.v558972 C v (w933418.v159054 α y) * (v.ν (D.w825404 (w933418.v083616 α) y') ^ k * w692049.v558972 C v y') ≤
    p ^ a * (w692049.v558972 C v (w933418.v159054 α y') * (v.ν (D.w825404 (w933418.v083616 α) y) ^ k * w692049.v558972 C v y))
def w510760 : Prop := w632955 fun {_ C _ _} e _ => ∀ j, ∃ a, w448691 C e.v j a
def w231710 (S : w911996) : Prop := ∀ D, Top.w976102 D → Lie.v114827 D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : w793557 p) j, c < p →
  w448691 (S.C D) v j ((j * p + 2) ^ c)
def w453838 : Prop := w632955 fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → w702952 e c₀ Y →
  v893965 D U t P.y → w714334 U t Λ P →
  w053045 P b γ → (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) → v424760 Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → w448691 C e.v (2 * N) a →
  ∃ x ∈ D.v460018 U P.y, ∃ (w : ℕ → w473129 D.n) (w' : w427199 D.n (w119390 p)) (E : w387038 e), w' ∈ w784683 D p 3 ∧ w977758 (fun M => (w M).1) w' ∧
    w737117 (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, v080436 p M → (w M ∈ D.w499190 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        w692049.v155653 C e.v E' M P.y (v089970 (w M) x) ∧ w692049.v155653 C e.v E' M (v089970 (w M) x) P.y

end w581521.w380013
