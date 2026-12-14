module
public import P.M61112
public import P.M85934
public import P.M34581
public import P.M95839

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w351061 NumberField Height MvPolynomial w439130.V.w618655 w439130.V.w618655.w798481 w439130.V.w874488
open Fintype (card)

def w173400 (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : w874488.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → w260337 g P T → w855163 g 𝒞 →
    (∀ i, v992012 g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, w440010 P.x y →
      w536890 (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def w216395 : Prop :=
  w173400 (fun g => w719260 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def w950978 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → v992012 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        v992012 (w719260 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (w719260 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def w964631 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, v992012 (2 ^ 2 ^ g) (ρ i)) → (∀ k, v992012 g (p k) ∧ v992012 g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def w803156 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  v992012 g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def w883391 (e : ℕ) (P : Pair) {F : Type} [Field F] (z : v294081 P.K F) : Prop :=
  ∀ f, w913216 e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def w812605 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → w260337 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
    ∃ z : v294081 P.K F, w883391 g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def w821595 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), w260337 g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, v992012 ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (w360299 P T → (∀ u j, w913216 g P.x u → w913216 (G g) P.x (P.w107538 j u)) ∧
    ∀ u, (∀ i, w913216 g P.x (u i)) → w913216 (G g) P.x (P.w965591 u))

def w188191 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : w874488.v748001 P m k f), f ≠ 0 → w260337 g P T → w360299 P T → w855163 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, w913216 (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, w913216 g P.x (u a i)) ∧ (∀ a, P.w965591 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w883391 (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w621167 P fun b => z.val (P.x b)) w636813 w348315

def w387874 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g ^ 3 → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∀ z : v294081 P.K ℚ, w883391 (G g) P z →
    (w536890 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def w440502 : Prop := ∀ E, w211494 E → w964631 fun g => E ((g + 1) ^ 3) + 1
def w328407 : Prop := ∀ E G, Monotone G → w044721 G → w964631 E →
  w803156 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def w023602 : Prop := v734797.v715517 → w788424 fun g => 2 ^ (10 * (g + 2) ^ 3)
def w402861 : Prop := w575420 → w426908 w044721 → w440502 → w328407 →
  (w788424 fun g => 2 ^ (10 * (g + 2) ^ 3)) → w724852 → w950978
def w312769 : Prop := ∀ a G G', v155653 a G G' → w821595 G → w737740 a G → w812605 a G'
def w932927 : Prop := ∀ a G G', v155653 a G G' → w821595 G → w188191 G'
def w067423 : Prop := ∀ E a G G', v155653 a G G' → w821595 G → w964631 E →
  w387874 (fun g => E (2 * (g + 1) ^ 4)) G'
def w237592 : Prop := w575420 → w739761 → w919304 → w426908 w821595 → w426908 w606052 →
  w422351 → w312769 → w932927 → w067423 → w440502 → w724852 →
  w173400 (fun g => w719260 3 (10 ^ 23 * (g + 1) ^ 60)) w360299
def w820996 : Prop := w866641 → w850248.w469660 → ∀ E q, w173400 E w360299 → w173400 E q

end w439130.V.v817492
