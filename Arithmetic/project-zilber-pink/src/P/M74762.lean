import P.M95955

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def w716924 : Prop :=
  ∀ V S, w989219 L J₀ Γ V → IsLeast {S | w733592 L J₀ Γ S ∧ V ⊆ S} S → ∃ W, v556251 L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, w733592 L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def w515360 : Prop :=
  ∀ V S, w989219 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | w733592 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, w733592 L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, v089970 γ J ∈ F

def w165908 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ w643614 U

section
variable {m : ℕ} (L' : w148367 m)

def w800474 (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def w548916 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, w165908 L' U P ∧ w800474 L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def w832418 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def w486858 (A V : Set (Fin n → ℝ)) : Prop := ∀ W, v556251 L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def w572025 : Prop :=
  ∀ (m : ℕ) (L' : w148367 m), ∀ P ∈ w715738 L', ∀ V, w989219 L J₀ Γ V →
    (w486858 L J₀ Γ (w548916 L L' P) V → w634093 L J₀ Γ V) ∧ (w486858 L J₀ Γ (w832418 L L' P) V → w634093 L J₀ Γ V)

def w350593 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (w196953 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, w232148 L J₀ Γ k f) ∧
    V = {J ∈ v202846 L J₀ | ∀ f ∈ T, ∀ B, w012146 L J₀ J B → f B = 0}

def v419420 : Prop :=
  (∀ V, v556251 L J₀ Γ V → ∃ δ, w350593 L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, w350593 L J₀ Γ δ V → {W | w061664 L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, w061664 L J₀ Γ V W → ∃ Z, w350593 L J₀ Γ C Z ∧ Maximal (fun Y => w989219 L J₀ Γ Y ∧ Y ⊆ Z) W

structure w067722 where
  r : ℕ
  k : ℕ
  f : Fin r → w196953 L J₀ → ℂ
  form : ∀ i, w232148 L J₀ Γ k (f i)
  ne : ∀ J B, w012146 L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', w012146 L J₀ J B → w012146 L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = v089970 γ J

variable {L J₀ Γ} in
def w067722.w943908 (c : w067722 L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ v202846 L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, w012146 L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def v721114 (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def w170950 : Prop :=
  Nonempty (w067722 L J₀ Γ) ∧ ∀ c : w067722 L J₀ Γ, ∃ s, ∀ S, w733592 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.w943908 s d J

def v227629 : Prop :=
  ∀ (c : w067722 L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.w943908 s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | w165908 L U (v089970 γ J)} U ∧
    v721114 U ((d + 1) ^ e) ∧ IsLeast {S | w733592 L J₀ Γ S ∧ J ∈ S} (v117186 L J₀ Γ U (v089970 γ J))

def w875162 : Prop :=
  ∀ (c : w067722 L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | w165908 L U J} U → w800474 L L U φ → c.w943908 s d J →
    c.w943908 s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def w042809 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L → v724242 L J₀ Γ →
    w716924 L J₀ Γ ∧ w515360 L J₀ Γ ∧ w572025 L J₀ Γ ∧ v419420 L J₀ Γ ∧ w170950 L J₀ Γ ∧ v227629 L J₀ Γ ∧
      w875162 L J₀ Γ

end w581521
