module
public import P.M98485
public import P.M94055
public import P.M34892

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.v542217
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev w007973 (ι : Type) : Type := v129527 K fun _ : ι => n
def w092630 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : w007973 K n σ →ₐ[K] w007973 K n ι := ev K _ fun s => w317477 p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : w300491 p β (w007973 K n (α ⊕ β)) := fun l =>
  w092630 p K (fun a => w317477 p _ K (.inl a)) den * w317477 p _ K (.inr l) - w092630 p K (fun a => w317477 p _ K (.inl a)) (num l)
def w445050 : w007973 K n (α ⊕ β) := (w092630 p K (fun a => w317477 p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def w138053 (A : w007973 K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : w300491 p (α ⊕ β) S),
  (w092630 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def w717044 {ι κ : Type} (t : ℝ) (k : ℕ) (r : w300491 p κ (w007973 K n ι)) : Submodule K (w007973 K n ι) :=
  (w360719 p (fun _ : κ => n) K 1 t ⊓ w271546 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def w103750 : Prop := ∀ {ι : Type} (c : ℕ) (w385141 : WittVector p (w007973 K n ι)), 0 < n → w385141.coeff 0 ≠ 0 →
  (∀ j < n, w385141.coeff j ∈ w271546 p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (w007973 K n ι)), WittVector.map (algebraMap _ _) w385141 * E = 1 → ∀ j < n,
    ∃ B ∈ w271546 p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (w385141.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def w111525 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  w445050 p K n (β := β) den ≠ 0 → ∃ T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = w445050 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ w271546 p _ K τ γ →
      T A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
      w445050 p K n den ^ (n * (b - t)) * T A ∈ w717044 p K n t b (rel p K n den num) * w271546 p _ K 1 (b + n * c * b : ℕ)
def w332132 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : v174850 fun _ : ι => n) (A : w007973 K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ w717044 p K n t k (fun i => w092630 p K (w317477 p _ K) (F i)) * w271546 p _ K 1 b →
  D p K I A ∈ w717044 p K n (t - v957260 p 1 I) k (fun i => w092630 p K (w317477 p _ K) (F i)) * w271546 p _ K 1 (b + c * k)
def w425830 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : w007973 K n ι)
  (I : v174850 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → v957260 p 1 I < e →
  let g := (w092630 p K (w317477 p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (g * A)} * w271546 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ w271546 p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * w271546 p _ K 1 (b + c * e)
def w455595 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ w271546 p _ K (τ ∘ e) γ → pull p K n e A ∈ w271546 p _ K τ γ) ∧
  (∀ I, ∃ I', v957260 p 1 I' = v957260 p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : w300491 p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (w199037 p _ K h) = w199037 p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : w300491 p κ (w007973 K n σ)) (r' : w300491 p κ' (w007973 K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, w647678 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (w783971 p K n k r).map (pull p K n e).toLinearMap ≤ w783971 p K n k r'
def v462320 : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : w007973 K n ζ), 0 < n → R ∈ w271546 p _ K 1 k →
  ∃ R' : w007973 K n (Option ζ), R' ∈ w548977 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def w397321 (a : α) : w007973 K n (α ⊕ β) := (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure v734020 {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : w007973 K n (α ⊕ β)) : Prop where
  deg : P ∈ w271546 p _ K 1 k
  loc : ∀ f, ∃ R ∈ w271546 p _ K 1 k, w138053 p K n den num (P - w397321 p K n (u f) * R)
  top : ∃ (Q : w007973 K n σ) (γ : ℝ) (A : w007973 K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ w548977 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ w271546 p _ K 1 k ∧
    w138053 p K n den num (w445050 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure w808508 {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : w007973 K n (α ⊕ β))
    (𝒳 : Submodule K (w007973 K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ w271546 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ w271546 p _ K τ γ → 𝒳 ≤ w271546 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ w271546 p _ K 1 k', w397321 p K n (u f) ^ a * B ∈ w271546 p _ K 1 k' ∧
    w445050 p K n den ^ E * (X - w397321 p K n (u f) ^ a * B) ∈ w783971 p K n k' (rel p K n den num) * w271546 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w445050 p K n den ^ E * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ w783971 p K n k' (rel p K n den num)) * w271546 p _ K 1 k'
end

def w008143 : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : w007973 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    w445050 p K n (β := β) den ≠ 0 → v734020 p K n den num e u k P → ∃ 𝒳, w808508 p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (w080701.w702044 p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def w249689 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → v665907 k Q J den → (∀ l, v665907 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, v023688 (z (.inl (u f))) / J → M ≠ 0 → v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ w271546 p _ (w080701.w702044 p) τ γ,
        v734020 p (w080701.w702044 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ v665907 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def v483322 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    w111525 p K n den num) ∧ w332132 p K n ∧ w425830 p K n ∧ w455595 p K n ∧ v462320 p K n
def w701079 : Prop := v483322 → w008143
def w808822 : Prop := w166550 → w528128 → v483322 → w008143 → w249689
def w705271 : Prop := v483322 → w249689 → w682469

end w439130.w966260.v542217
