import P.M83745
import P.M77482
import P.M99403

noncomputable section

open MvPolynomial w341306 w341306.w618655
open Filter hiding map

namespace w675311.E

section w731238
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def w231743 (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def v251885 (Z : Set L) (b : ℕ) (H : J → v288669 N L) (f : v288669 N L) : Prop := ∃ q : J → v288669 N L, (∀ j, w231743 Z b (q j)) ∧ f = ∑ j, q j * H j

def w939442 (c : ℕ) (G : J → v288669 N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → v288669 N L := Sum.elim G fun u => v015178 G u.1 u.2

def w536605 (y : ι → L) : Set L := insert 0 (Set.range y)

def w238639 (F : w572068 s N L) (z : v973332 s N → L) : v288669 N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def w300491 (G : J → v288669 N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def w906825 (n a b e : ℕ) (G : J → v288669 N L) : Prop := ∃ γ : w915440 N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, w300491 G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def w568591 (c d e : ℕ) (G : J → v288669 N L) : Prop := ∀ x, w300491 G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (v015178 G ι κ) ≠ 0 ∧ ∀ j, v251885 Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def w030279 (d e : ℕ) (G : J → v288669 N L) : Prop := (∀ l : Fin N → L, (∀ x, w300491 G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → v288669 N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, w300491 G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, w300491 G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : v288669 N L, f.IsHomogeneous d → (∀ x, w300491 G x → eval x f = 0) → v251885 Set.univ 0 G f

def v090508 (n d a b e : ℕ) (G : Fin (s + 1) → v288669 N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, w393319 Y (w258717 G) = 0 → Y = 0) ∧ w568591 (N - (n + 1)) d e G ∧ w030279 d e G ∧
    ((∀ l, v251885 Set.univ e (w939442 (N - (n + 1)) G) (X l ^ e)) → w906825 n a b e G)

def w837877 (Z : Set L) (c e : ℕ) (F : w572068 s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → v973332 s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (w393319 Y F) = Y u.1 u.2) ∧
      ∀ l, v251885 Z e (w939442 c fun t => w238639 F (z t)) (X l ^ e)

def w535378 (Z : Set L) (n a b e e' : ℕ) (G : J → v288669 N L) (γ : w915440 N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ w231743 Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → v288669 N L,
      (∀ u, w231743 Z e (h u) ∧ ∀ j, v251885 Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, v251885 Z e G (X l ^ k - ∑ u, h u * v015178 G u.1 u.2)) ∧
    (∃ k ≤ e, v251885 Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, v251885 Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def v174850 (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def w390519 (Z : Set L) (e : ℕ) (G : J → v288669 N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, v174850 Z e (P i j) ∧ v174850 Z e (P' i j)

def w466844 (n a b e : ℕ) (G : J → v288669 N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ w618655.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, w535378 {t | w618655.Val e y (u * t)} n a b e e' G γ) ∧ w390519 {t | w618655.Val e y (u * t)} e G

def w492574 (e : ℕ) (F : w572068 s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, w851393 e y (g i j)) ∧ ∀ α, w851393 e τ ((w547636 g F).coeff α)

open Classical in
def w439204 (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def w407273 (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def w073324 (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    w618655.v810589 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, w787591 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ w787591 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ w787591 e y (z l) ∧ w618655.v375591 e ξ (z l) (v l) ∧ ∀ h a, w787591 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    w310941 e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      w439204 (u.1.elim 1 τ * w668941 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    w310941 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => w439204 (u.1.elim 1 τ * w668941 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => w407273 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end w731238

def w236525 : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (v288669 N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → v288669 N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : v288669 (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → v288669 N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, w662836 I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def w932838 : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → v288669 N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (v015178 G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def w170443 (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → v288669 N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → v288669 N k), (∀ j, (G j).IsHomogeneous d) →
    w887255 n d a b (v609327 (gen G)) → Q N n a b k J G

def v215566 : Prop := w170443 fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ v795985 (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (v015178 G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def v752461 : Prop := w170443 fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (w939442 (N - (n + 1)) G)) →
  ∃ γ, w487496 n a b e (gen G) γ

def w924654 (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → v288669 N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → v288669 N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def w838211 : Prop := w924654 fun _ d _ _ _ _ G => ∀ c, w802996 c G ↔ ∀ e, w568591 c d e G

def w591315 : Prop := w924654 fun _ d k _ _ _ G => ∀ c, w802996 c G → ((∀ e, w030279 d e G) ↔ w678714 (gen G) ∧
  w958147 (v609327 (gen G)) ∧ ∀ f ∈ v609327 (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def w763607 : Prop := w924654 fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → w802996 (N - (n + 1)) G →
  (w906825 n a b e G ↔ ∃ γ, w487496 n a b e (gen G) γ)

def w563437 : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → v288669 N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (w371974 n d a b (w258717 G) ↔ ∀ e, v090508 n d a b e G)

def w408253 : Prop := w686899 fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → v288669 N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ w662836 (gen G) φ x) →
    ∀ e ≥ c, ∀ f : v288669 N k, f.IsHomogeneous e → f ∈ gen G

def w783066 : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : w572068 s N K), w294144 d F →
  (∀ Z, w837877 Z c e F → w837877 (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    w837877 Z c e (map φ F) → w966096 c d O F

def w498183 : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → v288669 N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (w390519 Z e (w910061 ι G) → w678714 (gen G)) ∧ ∀ γ, n + 1 ≤ N → w535378 Z n a b e e' (w910061 ι G) γ →
    w802996 (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ w487496 n a b e' (gen G) γ₀

def w271690 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → v288669 N K), n + 1 ≤ N →
  w128340 n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : w915440 N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → w535378 Z n a b e e' (w910061 φ G) fun l S => map φ (γ l S)

end w675311.E
