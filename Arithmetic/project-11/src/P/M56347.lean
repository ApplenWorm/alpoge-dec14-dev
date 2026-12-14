import P.M93603
import P.M30371

section

noncomputable section

namespace w403962.w487073

open w357961 w357961.w560388.w846893 NumberField Module _root_.w351061 Height

structure w241067 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev v298554 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace w241067

variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) (κ : w241067 Φ B s)

def w719260 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : v298554 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def w464261 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def v732368 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def w042895 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin s => n) (R : v129527 (w080701.w702044 p) fun _ : v298554 Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (T : w300491 p (Fin s) S) (Θ : WittVector p S)
    (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    IsUnit (w002467 c' T 𝓜.dl) → w678977 c' T Θ 𝓜.W = 0 →
    (∀ f, w002467 c' T 𝓜.dl * v f = w678977 c' T Θ (𝓜.el f)) →
    ev (w080701.w702044 p) _ T Q =
      (κ.w464261 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (κ.w719260 𝓜 v u) R

theorem w340485 (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : w241067 Φ B s | κ.v732368 l c W A}.Finite := by
  let g : w241067 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end w241067

def w517946 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : w759676.w972680 γ s Φ B) (c : γ → Λ)
    (M : w759676.w251255 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.w632952 β = M.gen (𝓜.w353116 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (w002467 (τ ∘ c) T 𝓜.dl) → w678977 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, w002467 (τ ∘ c) T 𝓜.dl * v f = w678977 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def w787351 {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (w241067 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (w080701.w702044 p),
    w215010 I c →
    ∃ Q : v129527 (w080701.w702044 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ w271546 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ w271546 p _ _ 1 k ∧ κ.w042895 𝓜 l D p n c Q R

def w664717 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), w472808 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (w080701.w702044 p)), w215010 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (w080701.w702044 p)) 𝒜] (g ρ : ℕ)
    (M : w759676.w251255 (WittVector p (w080701.w702044 p)) 𝒜 s g ρ Φ B), w517946 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : v129527 (w080701.w702044 p) fun _ : Fin s => m + 1) (κ : w241067 Φ B s),
    M.w615009 p (w080701.w702044 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ w271546 p _ _ 1 (D + k : ℕ) ∧ κ.w042895 𝓜 l D p (m + 1) c Q R

def w915604 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : w759676.w972680 γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → w241067 Φ B s)
      (b' : FinitePlace F → w241067 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).v732368 l c W A ∧ ∀ i, w ((a' w).w719260 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).v732368 l c W A ∧ ∀ i, w ((b' w).w719260 𝓜 v u i) ≤ 1) ∧
      l * w439130.V.w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        w136331 (fun κ : w241067 Φ B s => κ.w464261 𝓜 l D v u) a' b'

end w403962.w487073
