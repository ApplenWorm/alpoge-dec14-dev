import P.M04379

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v748001 (w714333)
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012 w332159)
open w357961.w080701 (w702044)
open w351061 (ht)
open Fintype (card)

def w712334 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : w300491 p κ S) : Submodule K S :=
  (w360719 p (fun _ : κ => n) K 1 1 ⊓ w271546 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def v524605 {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure w712604 (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace w712604
variable {γ ι ζ φ μ κ : Type} (𝒜 : w712604 γ ι ζ φ μ κ)
def v074912 (g : ℕ) : Prop :=
  v992012 g 𝒜.D ∧ (∀ j f i, v992012 g (𝒜.z j f i)) ∧ (∀ j f, v992012 g (𝒜.β j f)) ∧ ∀ i, v992012 g (𝒜.ρ i)
def v738330 (j : μ) : v748001 γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def w267112 (p : ℕ) [Fact p.Prime] (n k len : ℕ) (w002935 : ℕ → μ) (c : γ → v608917 p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p ι S) (E : WittVector p S),
    let val := w021680 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) x
    val 𝒜.D * E = 1 → v524605 (w714333 p (w702044 p) n (fun o : Option ι => o.elim E x) k)
      (w712334 p (w702044 p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (w702044 p) {(E * val (𝒜.β (w002935 a) f)).coeff 0 ^ p ^ (n - 1)} *
        w714333 p (w702044 p) n (fun i => E * val (𝒜.z (w002935 a) f i)) k) len
end w712604

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (v608917 p)) (num : β → MvPolynomial α (v608917 p))
  (ρ : κ → MvPolynomial α (v608917 p))
def w348885 (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (w702044 p) S] (x : w300491 p (α ⊕ β) S) (E : WittVector p S),
    w092630 p (w702044 p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * w092630 p (w702044 p) (x ∘ .inl) (num l)) →
    let 𝒪 := w714333 p (w702044 p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := w712334 p (w702044 p) n k fun i => w092630 p (w702044 p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (w702044 p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : w007973 (w702044 p) n (α ⊕ β), P ∈ w271546 p _ _ τ (γ a) ∧ P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧
        q ∈ Submodule.span (w702044 p) {ev (w702044 p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (w702044 p) _ x (P - w397321 p (w702044 p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def w902689 {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def w570292 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : w300491 p (α ⊕ β) S)
  (A : w007973 K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (w092630 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    w138053 p K n den num A

def w279194 : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (v608917 p)) (num : β → MvPolynomial α (v608917 p)) (ρ : κ → MvPolynomial α (v608917 p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → w348885 p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → v608917 p, (∀ i, eval x (w902689 den num ρ i) = 0) →
      w546075 p n (3 * len) k' x (w902689 den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def w580424 : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → v992012 g den → (∀ l, v992012 g (num l)) →
  (∀ i, v992012 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    w505932 den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, w021680 c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ w370835 (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), g < p → IsUnit (s M) →
      w348885 p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def v710062 {γ ι φ μ : Type} (j : μ) : Option γ ⊕ v810589 ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def w487071 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : w712604 γ ι ζ φ μ κ) (n k len g : ℕ) (w002935 : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, w807485 (𝒜.v738330 j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.v074912 g →
  (∀ j, v992012 g (den j) ∧ v992012 g (cof j) ∧ ∀ l, v992012 g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, w021680 c' x (ρ' i) = (c' none * x (.inl none)) ^ g * w021680 c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → v608917 p) (c : γ → v608917 p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.w267112 p n k len w002935 c → ∀ (τ : _ ⊕ μ × v834387 ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    w348885 p n (specialize c' (∏ j, rename (v710062 j) (den j)))
      (fun l => specialize c' (rename (v710062 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (v710062 j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (w002935 a, .inr 0)) τ
      (fun a => τ (.inl (.inr (w002935 a, .inr 1))) + s' (w002935 a) + (n * k : ℕ) * s (w002935 a)) k' len

def w825288 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : w712604 γ ι ζ φ μ κ) (n len y g : ℕ) (w002935 : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.v074912 g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.w267112 p n g len w002935 c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (v274497.v319926 c + w067547 (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    w021680 c t 𝒜.D ≠ 0 → (∀ j f, w021680 c t (𝒜.β j f) ≠ 0) → (∀ i, w021680 c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (w021680 c t (𝒜.z j (a j w) i) / w021680 c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (w021680 c t (𝒜.z j (b j w) i) / w021680 c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      w136331 (fun f => w021680 c t (𝒜.β (w002935 i) f) / w021680 c t 𝒜.D) (a (w002935 i)) (b (w002935 i))

def w932107 : Prop := v748001.w800262 → w570292
def w044297 : Prop := v483322 → v748001.w800262 → w570292 → w279194
def w442511 : Prop := w155274 → w575420 → v274497.w274498 (v538031 0 1) →
  v274497.w225078 fun y => (y + 2) ^ (6 * 10 ^ 18)
def w814486 : Prop := w155274 → w575420 → w668615 → w618655.v477383.w709533 (v538031 0 1) →
  (v274497.w225078 fun y => (y + 2) ^ (6 * 10 ^ 18)) → w279194 → w580424 fun y => (y + 2) ^ (2 * 10 ^ 19)
def w649736 : Prop := v748001.w800262 → v621234.w309416 → w487071 fun g => (g + 2) ^ 20
def w481553 : Prop := w155274 → w575420 → w053831 → w618655.w450958 →
  w451509.w583528 (v538031 0 1) → w618655.v477383.w341158 (v538031 0 1) → w332159 (v538031 0 1) →
  (w487071 fun g => (g + 2) ^ 20) → (w580424 fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  w825288 fun y => (y + 2) ^ 10 ^ 20

end w439130.w078010
