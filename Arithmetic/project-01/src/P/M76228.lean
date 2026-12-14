import P.M57602

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 MvPolynomial

def w731930 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ w731930 k x

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def v721114 (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def v185394 (s : ℕ) : Prop := (∀ γ ∈ Γ, w323984 L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, w323984 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def v005280 (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => w989219 L J₀ Γ Y ∧ Y ⊆ Z) W

def v468098 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (w196953 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, w232148 L J₀ Γ k f) ∧
    V = {J ∈ v202846 L J₀ | ∀ f ∈ T, ∀ B, w012146 L J₀ J B → f B = 0}

def w931419 (C : ℕ → ℕ) : Prop := ∀ V, v556251 L J₀ Γ V → (∃ δ, v468098 L J₀ Γ δ V) ∧ ∀ δ, v468098 L J₀ Γ δ V →
  {W | w061664 L J₀ Γ V W}.Finite ∧ {W | w061664 L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, w061664 L J₀ Γ V W → ∃ Z, v468098 L J₀ Γ (C δ) Z ∧ v005280 L J₀ Γ W Z

def w499190 (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | w323984 L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def w117227 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ)

def v439092 (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, w012146 L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure v827334 (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, w232148 L J₀ (w499190 L J₀ M) k (θ i)) ∧
    ∀ j f, w232148 L J₀ (w499190 L J₀ M) (k * j) f → ∀ x ∈ v439092 L J₀ θ (v202846 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, w012146 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ v439092 L J₀ θ (v202846 L J₀)
  sep : ∀ J ∈ v202846 L J₀, ∀ J' ∈ v202846 L J₀, v439092 L J₀ θ {J} = v439092 L J₀ θ {J'} → ∃ γ ∈ w499190 L J₀ M, J' = v089970 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, w117227 R P) ∧ v439092 L J₀ θ (v202846 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def w651722 (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ v202846 L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ v439092 L J₀ θ {J}, eval x P = 0}

def v715206 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def w571007 (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ v232593 L J₀ U, J = v089970 γ J'}

def w133511 (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | w061664 L J₀ Γ V W}.Finite ∧ ({W | w061664 L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w061664 L J₀ Γ V W → (∃ Z, w651722 L J₀ θ K ω Z ∧ v005280 L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | w733592 L J₀ Γ S ∧ W ⊆ S} S ∧ w571007 L J₀ Γ ω' S

def v475981 (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), w499190 L J₀ M ≤ Γ → Γ ≤ w499190 L J₀ 1 → ∀ V, v556251 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), v715206 D K ∧ ζ ∈ K ∧ w651722 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → v715206 D K → ζ ∈ K → w651722 L J₀ θ K δ V →
      w133511 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def w927159 (s : ℕ) : ℕ := ack 20 (s + 9)
def w131897 (n κ δ e : ℕ) : ℕ := w731930 (n ^ 2 + 99) (δ + e + κ)

def v783589 (P : ∀ {n : ℕ} (_ : w148367 n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ w715738 L → v721114 L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def v419420 : Prop := v783589 fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ C κ,
  v827334 L J₀ θ M R ζ ∧ v475981 L J₀ θ M ζ C κ
def w363232 : Prop := v783589 fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ,
  v827334 L J₀ θ M κ ζ ∧ v475981 L J₀ θ M ζ (w131897 n κ) κ
def v274497 : Prop := v783589 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ) ζ,
  v827334 L J₀ θ M s ζ → v475981 L J₀ θ M ζ (w131897 n (w927159 s)) (w927159 s)
def w170950 : Prop := v783589 fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ, v827334 L J₀ θ M (w927159 s) ζ
def w374723 : Prop := v783589 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ,
  v827334 L J₀ θ M (w927159 s) ζ ∧ v475981 L J₀ θ M ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s))
def w237394 : Prop := ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ w715738 L → v721114 L s → v185394 L J₀ Γ s → w931419 L J₀ Γ fun δ => ack 22 (δ + s + 1)
def w324661 : Prop := ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ w715738 L → v724242 L J₀ Γ → ∃ C, w931419 L J₀ Γ C

theorem w001584 (s : ℕ) : s ≤ w927159 s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem w577406 (a : v274497) (b : w170950) : w374723 := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (w927159 s) h₀ ⟨h₁.1.trans (w001584 s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast w001584 s)⟩
    h₂ h₃ (h₄.trans (w001584 s)) r θ ζ h⟩

end w399838
