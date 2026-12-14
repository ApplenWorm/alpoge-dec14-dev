module

public import P.M57404

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X w309906 : Type} [Fintype X] [Fintype w309906]

def w645653 {D : Type} [Fintype D] (𝒜 : w892357) (c nR N : ℕ) (en : D → Bool → w309906 → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → w309906 → (R → F) → ℕ) (w501155 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877), card R ≤ nR ∧
    v162585 𝒜.P 𝒜.k 𝒜.f w501155 V ∧
    v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V (fun ω (a : X → Λ → 𝒜.W) => v777704 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, w300739 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def w418758 (𝒜 : w892357) (c : ℕ) (D : Type) [Fintype D] (nR N K w370372 s : ℕ) (w974855 Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ w974855 ∧ v735472 w370372 s π ∧ w645653 𝒜 c nR N (w855738 π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def w633581 (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def w307730 (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev w383603 (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (w307730 row s) → W) → w654877
def w375796 {W : Type} [Fintype W] (D j : ℕ) (p : w049791) (A : w383603 W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → w654877,
    (∀ x, w279396 D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ)
def w679305 (𝓕 : w441728) (p : w049791) (j : ℕ) : Prop :=
  ∃ A : w383603 𝓕.W, w375796 𝓕.D j p A ∧ ∀ row s side, 𝓕.w588642 (j + 1) _ (A row s side)

def w469127 (h β ld : ℕ) (s : w599270) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev w767177 (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : w599270, H → (Bool × Fin β ⊕ (Bool × G) × Fin (w469127 (card H) β ld s) → W) → w654877
def w754777 {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : w049791) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : w767177 W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, w279396 D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (w469127 (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def w619460 (𝓕 : w441728) (p : w049791) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : w767177 𝓕.W H G β ld, w754777 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.w588642 (j + 1) _ (A s v)
def w372381 {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def w056596 {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : w614186) (Λ : Type) (cl w995636 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → w654877,
      w765278 (c * (card J + 1)) (w372381 f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, v777704 (∀ j, x (a j) (cl j) = x (b j) (w995636 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, v777704 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def w162142 : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (v188849 k), w056596 f₁ d β ld lam

def w892357.v724991 (𝒜 : w892357) (hyp : w441728 → w049791 → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def w737117 (hyp : w441728 → w049791 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : w892357) nR N K w370372 s (B : ℕ) (w974855 Φ : ℝ), 𝒜.v364617 → 𝒜.v724991 hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * w370372 < 2 ^ s → w974855 ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.v115716 c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w974855 → w418758 𝒜 c D nR N K w370372 (s + f) w974855 Φ →
    w418758 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * w370372) s (w * w974855) (l * Φ + c' * w974855 ^ 2)
def w565168 (hyp : w441728 → w049791 → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : w892357) (nR N K w370372 s B : ℕ), 𝒜.v364617 → 𝒜.v724991 hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * w370372 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → w418758 𝒜 0 D nR N K w370372 (s + f * I) B (B ^ 2) →
    ∃ Γ : v479324 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      w418758 { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * w370372) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def w058635 : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (v188849 k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    w565168 (fun 𝓕 p j => w679305 𝓕 p j ∧ w619460 𝓕 p j fl β ld) D c f e

end
end w357961.v810778.v900361
