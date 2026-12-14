import P.M77030

section

open scoped BigOperators
noncomputable section
namespace w403962.w820376.w552837
open w439130 MvPolynomial NumberField w357961 w357961.w560388.w846893 w439130.V
    w820376.w057328
  w439130.V.w618655
open Fintype (card)

section w956067
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def v015178 (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end w956067

def w255620 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (v015178 M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def w652294 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, v015178 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure w636955 (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def w636955.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S) :
    w636955 ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def w426520 {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : w636955 ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure w289150 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace w289150
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : w289150 σ s s' r) {S : Type}
  [CommRing S]
  (z : w636955 (σ ⊕ Fin r) s s' r' S)

def w225876 (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def v798554 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def w382262 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def v408170 (i : Fin (s + r + 1)) : S := lead (κ.w382262 z) κ.τ i

def v929462 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def w049674 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def v493246 : v696134 (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.v929462 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then v015178 (κ.w382262 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.v408170 z (j.natAdd s).succ, 1 - κ.w049674 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else v015178 (κ.w382262 z) κ.τ (j.natAdd s) l,
      κ.v408170 z (j.natAdd s).succ, κ.w049674 (s + j) - κ.w049674 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.v408170 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.v408170 z (j.natAdd s).castSucc,
      κ.w049674 (s + j + 1) - κ.w049674 (s + j), 0)

def w464261 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.v408170 z (Fin.last _) ^ l', κ.v408170 z ⟨s, by omega⟩ ^ l',
    l' * (κ.w049674 (s + r) - κ.w049674 s) - κ.v798554 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def v703907 (W : ℕ) : Prop := κ.w225876 W ∧ IsUnit (κ.v929462 z) ∧ ∀ i, IsUnit (κ.v408170 z i)
end w289150

def v687809 (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def w434779 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : v963597 σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.w588642 x V A →
  𝓛.v645707 x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  w360535 x V (J / k) → let z := w426520 ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (w568087 : InfinitePlace ℚ → w289150 σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → w289150 σ s 𝓛.s r), (∀ b, w351061.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range w568087 ∪ Set.range κ₁, κ.v703907 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (v687809 u (w568087 w).real ((w568087 w).v493246 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (v687809 u (κ₁ w).real ((κ₁ w).v493246 z i)) ≤ 1) ∧
    J ≤ w403962.w136331 (fun κ : w289150 σ s 𝓛.s r => v687809 u κ.real (κ.w464261 z D W l')) w568087 κ₁

structure w851305 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : w636955 (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  w667821 : ψ → w289150 σ s s' r
  classes : v995985 Φ (Bool × Bool) ψ (v696134 (σ ⊕ Fin r) r' r)

def v760179 {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def w851305.w323743 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : v963597 σ r)
    (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      w002467 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, w002467 c z.x (𝓛.ρ i) = 0 ∧ (w408800.v126221.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (v882934 fun i => w408800.v126221.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, w002467 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w002467 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        w002467 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.w667821 f).v703907 z W ∧ v760179 v (𝒩.w667821 f).real (some (𝒩.classes.β f))
    ((𝒩.w667821 f).w464261 z D W l') ∧ ∀ i, v760179 v (𝒩.w667821 f).real (𝒩.classes.z f i)
        ((𝒩.w667821 f).v493246 z i)

def w750940 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : v963597 σ r)
  (𝓜 : w759676.w972680 γ 𝓛.s Φ Unit) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), w215010 I c →
      w957938.w320435 𝓜 c T Θ v →
    𝒩.w323743 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, w215010 I c →
      w037331 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def w435798 (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : v963597 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.v074912 g → card γ' ≤ g →
      (∀ k, w351061.ht (c' k) ≤ Λ) →
  (∀ i, (w408800.v126221.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.w588642 x V A → 𝓛.v645707 x A
      ν Λ →
  (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) →
  (w764877 (G g) (G g * (𝓛.v319926 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : w759676.w972680 γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), v225906 (G g) 𝓜 I ∧
        𝒩.classes.v074912 (G g) ∧
    w215010 I c ∧ (∀ k, w351061.ht (c k) ≤ G g * (𝓛.v319926 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), w215010 I c'' →
      w957938.w320435 𝓜 c'' T Θ v' → 𝒩.w323743 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    w957938.w320435 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, w351061.ht (v f) ≤ G g * (𝓛.v319926 + Λ + ∑ l, w351061.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = w426520 ε x V A ν ∧
    ∀ κ : w289150 σ s 𝓛.s r, κ.v703907 (w426520 ε x V A ν) W → κ ∈ Set.range 𝒩.w667821

def w247201 : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  w764877 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → w759676.w764877 e m J t

def w242641 : Prop := w255620 → w652294 → w434779
def w133384 : Prop :=
  w494645.w923000 → w652294 → w636801 → w694892 → w579700 →
      w750940
def w055664 : Prop := w450958 → w575420 → ∀ a G G', w820376.w057328.v155653 a G G' →
    w878190 a G → w435798 a G'
def w550665 : Prop := w575420 → w434779 → w750940 → ∀ a G G',
  w820376.w057328.v155653 a G G' → w435798 a G → w517102 a G → w203833 a G'
def w455043 : Prop := w575420 → w247201 → (∀ a, w203833 a (w522146 a)^[9 ^ 8]) → w885023

end w403962.w820376.w552837
