import P.M43977
import P.M40018
import P.M36030

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open w803620 (w387038 w161820 w703009 w046856 w558847 w558999 w988133)
open w341306.w618655 (Val w787591 w851393 v810589 v375591 w310941 v511422 w641148 w686899)
open w955610 (w001567)
open w740347.w196953.J (w707046)
open w419881.w688233
section w395860
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def w859874 (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ v810589 E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, v511422 (u j) (v j) ≠ 0 ∧ ∀ i, v375591 b τ (u j i) fun a => v j a i) ∧ w310941 b (fun _ : Unit => (0 : L)) (fun j => w641148 (v511422 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def w805659 (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ w859874 (E b) b m τ u f
def w433119 (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), w859874 E b m τ u f ∧ w787591 n y f ∧ ∀ i, w787591 n y (τ i) ∧ ∀ j, w787591 n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def v749107 (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def w875754 [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ w387038 (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * w707046 D u ^ m
def w201609 [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, w851393 n y (a w)) ∧ P = v752736 a
def w497977 (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, w851393 n y (a l)) ∧ (∀ o, w851393 n y (q o) ∧ w787591 n (Sum.elim a η) (η' o)) ∧ (∀ o, w787591 n (Sum.elim a η') (η o)) ∧ w201609 n y χ ∧ w201609 n y A ∧ w201609 n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', v375591 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def w947202 (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, w851393 C (Sum.elim κ (η ∘ .inr)) (η o) ∧ w787591 C (Sum.elim κ ξ) (η o)) ∧ ∀ o, w787591 C (Sum.elim κ η) (f o)
def v426013 (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, w201609 n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, w497977 n y η m (f o)) ∨
  (∃ P, w201609 n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (v749107 N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (v749107 N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ w433119 (R n b - 1) b n (pre e n)
def w564480 (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def v667774 (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def w811387 (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ w947202 m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ w875754 k (η ∘ .inr) m (f o)
end w395860
def w464237 (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def w693866 : Prop := ∀ E, Computable E → ∃ R, w564480 E R
def w659161 : Prop := w464237 fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (w787591 b y t → w787591 b' z t) ∧
    (w851393 b y t → w851393 b' z t) ∧ ∀ v, v375591 b y t v → ∃ v', v' ∘ s = v ∧ v375591 b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, w787591 n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, w851393 n (Sum.elim y (pre e n)) t)
def w865545 : Prop := ∀ E, w464237 fun K _ _ => w464237 fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → w805659 Ω E → w805659 K E
def w805600 : Prop := ∃ E, Computable E ∧ w805659 ℚ E
def w205746 : Prop := ∀ E, w464237 fun W _ _ => w909576 ℚ W → w805659 W E → Algebra.IsAlgebraic ℚ W
def w928547 : Prop := ∀ E, w464237 fun Ω _ _ => w464237 fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, w433119 (E b) b n (pre (φ ∘ e) n) → ¬ w805659 Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ w805659 Ω E → ∃ b, ∀ᶠ n in atTop, w433119 (E b) b n (pre (φ ∘ e) n))
def w881521 : Prop := ∀ E, w988133 fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → w805659 Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ w001567 F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ w001567 F ξ ≤ w001567 F x ∧ P ∉ w001567 F x) → ∀ W : IntermediateField F L, w909576 F W → W = ⊥

def w764964 : Prop := w046856 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ w001567 k η, Irreducible χ → w001567 k η = Ideal.span {χ}) ∧ (w001567 k η ≠ ⊥ → ∃ χ ∈ w001567 k η, Irreducible χ)
def w550765 : Prop := w558847 fun k _ _ _ _ _ _ _ u D => ∀ m f, w875754 k u m f → ¬ w161820 D m (fun _ => 1) f
def w435401 : Prop := w558847 fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ w161820 D m (fun _ => 1) f → w875754 k u m f
def w335341 : Prop := w803620.w170348 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → w803620.v810589 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, w875754 k u m f → w875754 F (j ∘ u) m (j f)
def w335149 (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def w332352 : Prop := w335149 fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, w851393 n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), w201609 n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, w201609 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def w811810 : Prop := w335149 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  w497977 n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → w875754 k (η ∘ .inr) m f
def w229242 : Prop := w335149 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  w875754 k (η ∘ .inr) m f → ∀ᶠ n in atTop, w497977 n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def w243048 : Prop := w686899 fun σ C => w558999 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  w803620.v893965.v468098 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → v667774 k C fun i => aeval ξ (a i) / aeval ξ b
def w989175 : Prop := w686899 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, w558847 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ w803620.v657442 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, w161820 D m (fun O => w803620.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def w604155 : Prop := w686899 fun σ C => σ ≤ C ∧ w558999 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), w803620.v893965.v468098 σ X → w685947 σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    w811387 m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def w838790 : Prop := w817750 fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), w417231 Γ E → w417231 Γ b → w417231 Γ n → w295602 Γ y → w418122 Γ fun a => w433119 (E a) (b a) (n a) (y a)
def w374076 : Prop := w817750 fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, w417231 Γ n → w417231 Γ m → w417231 Γ s → w417231 Γ r → w295602 Γ y → w295602 Γ η → w193074 Γ f →
  w418122 Γ fun a => w497977 (n a) (y a) (η a) (m a) (f a)
def w482937 : Prop := ∀ (Γ : w632472) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → w417231 Γ n → w417231 Γ m → w417231 Γ C → w417231 Γ N → w417231 Γ s → w417231 Γ r →
  w295602 Γ κ → w295602 Γ e → w295602 Γ ξ → w295602 Γ η → w295602 Γ f → w418122 Γ fun a => w947202 (m a) (κ a) (ξ a) (η a) (f a) → v426013 R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def w210731 (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, w947202 m κ ξ η f → P (m + C + N + s + r) fun R n => v426013 R n m κ e ξ η f
def w327128 : Prop := ∀ E R, w564480 E R → w210731 fun _ O => ∃ n, O R n
def w482878 : Prop := ∀ E R, w564480 E R → w686899 fun σ c => w210731 fun s O => s ≤ σ → ∃ n ≤ c, O R n
def w915406 : Prop := w327128 → w482878

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := w686899 fun σ c => w558999 fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → w811387 m κ ξ j η f → w464237 fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), w703009 ℚ Ω → (∀ i, w001567 k ξ ≤ w001567 k (v749107 N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ w001567 k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (v749107 N κ (ρ ∘ e) i) P = 0
def w849985 : Prop := w482878 → Core fun L _ => Nonempty (L →+* ℂ)
def w554785 : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def w424917 : Prop := w604155 → (Core fun _ _ => True) → v419420
def w477803 : Prop := w558999 fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → w685947 σ {x | eval x F = 0}
def w720146 : Prop := w686899 fun σ B => w558999 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), w803620.v893965.v468098 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ w803620.v893965.v468098 B Z
def w696546 : Prop := w720146 → v419420 → v748001 ∧ v028199
theorem v044035 (w996675 : w604155) (qc : w327128) (qs : w915406) (snd : w849985) (w518208 : w554785) (top : w424917) (w336925 : w477803) (cmp : w720146) (w511153 : w696546) : v690086 :=
  have u := top w996675 (w518208 (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ w336925 k N σ δ F n l d o s)⟩, w511153 cmp u⟩
end w258468
