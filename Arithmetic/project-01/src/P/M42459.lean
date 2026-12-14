import P.M62711
import P.M23913
import P.M91928
set_option autoImplicit false

noncomputable section
namespace w249175
open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure w911996 (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, w292459 Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  w502884 : v885827 Λ
  w314679 : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ w457959 (RingHom.id ℂ) Λ' f
  w069986 : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def w799124 {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, w478944 η (y a) ∧ w478944 η' (y' a)
end
def w671555 (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def w667884 : Prop := ∀ g, 0 < g → 9 * (1 + w731930 1 g) * (w731930 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + w731930 1 g * d) ≤ ack 11 (g + d)
def w720146 : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def w020474 : Prop := w671555 fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), w911996 e Λ u H y →
  w483981 (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * w626589 (ht ∘ y) a| ≤ C
def w385617 : Prop := w671555 fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), w911996 e Λ u H₁ y₁ → w911996 e Λ u H₂ y₂ → w911996 e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * w626589 (ht ∘ y₁) a ≤ k * w626589 (ht ∘ y) a
def w628073 : Prop := w671555 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  w292459 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → w911996 e Λ u H' y' → w799124 y y'
def w357499 : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, w478944 (y a) (y b) → a = b) → w799124 y z → (∀ a, w478944 (y (ρ a)) (s ∘ y a)) →
    (∀ S, v510590 y S ⊆ v510590 z S ∧ v510590 y S ⊆ v510590 (fun a => w401430 (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → w478944 (z (ρ a)) (s ∘ z a)) → ∀ a, w478944 (z (ρ a)) (s ∘ z a))
structure w703009 {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → w529675 (Fin h) 4 → Q)
    (τ : w811617 (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ w433119 h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = v382633 a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, v821038 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, v821038 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def w535948 (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (w811617 (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, w558391 e W c ε θ → P e W ε θ
def w335149 (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → w529675 (Fin h) 4 → Q) → (w811617 (Fin h) → w529675 (Fin h) 4 → Q) →
    (w811617 (Fin h) →+ T) → Prop) : Prop := w535948 fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, w703009 (T := T) e W x τ ρ → P x (w972854 4 ε θ) τ
def w188430 : Prop := w535948 fun e W ε θ => (∃ L, v307400 (w972854 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), w703009 (T := T) e W x τ ρ
def w284246 : Prop := w335149 fun x ξ τ => (∀ a b, w478944 (x a) (x b) → a = b) ∧ (∀ a, w478944 (ξ a) (x (τ a))) ∧ (∀ b, b ∈ v510590 x (Set.range τ)) ∧
  ∀ L, v307400 ξ L → v176951 x L
def w400571 : Prop := w335149 fun x _ _ => w704041 x
def v080436 {h : ℕ} (k : w036667) (ε : ℚ → Q) (θ : w811617 (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, w239205.w140551 ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ w829584 _ → U a - a ∈ w829584 _) ∧ R s N U
def w828721 : Prop := w535948 fun {h} _ _ ε θ => ∀ k, (v080436 k ε θ fun _ _ _ => True) → v261831 k (16 ^ h) (w972854 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → w239205.w140551 ε θ s (32 * N) U → (∀ a, 32 • a ∈ w829584 _ → U a - a ∈ w829584 _) → N • a ∈ w829584 _ →
    s ∘ w972854 4 ε θ a = w972854 4 ε θ (U a)
def w179820 {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, w443008 W (v382633 (y a)) = N *ᵥ w443008 Ω (v382633 a)) ∧ ∀ a a' b b', w443008 Ω a' = Complex.I • w443008 Ω a →
    w443008 W b = N *ᵥ w443008 Ω a → w443008 W b' = N *ᵥ w443008 Ω a' → sym b' b ≤ C * sym a' a
def w221024 : Prop := w535948 fun {h} _ W ε θ => ∀ k : w036667, FiniteDimensional ℚ k → (v080436 k ε θ fun _ _ _ => True) →
  ∀ y : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h), w270328 W W y → (∀ l ∈ w829584 _, y l ∈ w829584 _) →
    y ∈ AddSubgroup.closure {y' | w179820 W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ w829584 _, y' l ∈ w829584 _}

def w778952 : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), v885827 Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (v229546 H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), w421579 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ w443008 Ω a ∈ Λ → a ∈ w433119 g) ∧ (∀ a ∈ w433119 g, N *ᵥ w443008 Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω b)).im
def w370870 : Prop := ∀ (K : w036667) [NumberField K] (A : w589644 K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ w632472 A e), (∀ t : ℚ, e (ε t) = ex t) → w062698 A Ω j →
  ∃ (M : w870640) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ w269095 A X π ∧ ∀ a, v790910.w300491.map A e rfl (π a) = j (v382633 a)
def w549248 : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), w421579 W →
  (∀ l ∈ Λ, ∃ b ∈ w433119 h, w443008 W b = N *ᵥ l) → ∃ H ϑ, w292459 Λ H ϑ ∧ (∀ z w b b', w443008 W b = N *ᵥ z → w443008 W b' = N *ᵥ w →
    (v229546 H z w).im = 16 * sym b b') ∧ ∀ z b, w443008 W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • v821038 4 W b
def w655437 : Prop := w671555 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (w769879 : _ → I' → ℂ) (y : G → I → Q),
  w292459 Λ H ϑ → w292459 Λ H' w769879 → (∀ z, ϑ z ≠ 0 ∧ w769879 z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), w769879 z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), w769879 z = c • (e ∘ η)
def w488032 : Prop := w671555 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), w911996 e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ v510590 y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def w456900 : Prop := w671555 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  w292459 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ v510590 y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end w249175
