import P.M75305
import P.M58596
import P.M26085
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.w624951
open Matrix Complex MvPolynomial w581521.w063846 w581521.H
open w810138.w250134 (w153745 w059768)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382)
open w581521.w964983.P (w902096)
open w581521.N (w117227)
open w581521.w234091 (v778588 w776185)

structure w580425 (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace w580425
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : w580425 A N)
def w324956 : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => w324956 w (R.d a f)
def w515110 {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.w324956 w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.w324956 w f = 0
def w874362 (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : w427199 N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end w580425
def w407817 (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), w580425 A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : w580425 A N), P A N R
abbrev w123946 (z : ℂ) : Prop := IsAlgebraic ℚ z
def w524790 {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def w895011 : Prop := w407817 fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, w123946 (P.coeff ν) ∧ ∀ t r, w123946 ((Q t r).coeff ν)) → w123946 l →
  (∀ a, w123946 (Λ a) ∧ ∀ r, w123946 (R.w324956 [a] (G (b r)))) → (∀ t, w123946 (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.w324956 w (G (b' r)) = l * (w.map Λ).prod * R.w324956 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : w427199 n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : w870640) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, w117227 K (R.w515110 G M) (2 ^ (M + 2) ^ c)
def w846463 : Prop := w407817 fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.w874362 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def w475849 : Prop := ∀ (K : w870640) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, w407817 fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), w117227 K (R.w515110 t M ∪ R.w515110 f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  w524790 j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    w153745 p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ w524790 j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def w159975 : Prop := ∀ (K : w870640) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : w580425 A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → w427199 N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  w117227 K (R.w515110 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  w117227 K (R.w515110 φ M ∪ R.w515110 (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.w874362 (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.w874362 (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def w878822 : Prop := ∀ (N : ℕ) (J W : w427199 (N + 1) ℂ) (T : w427199 N ℂ), (∀ i j, w123946 (J i j)) → (∀ i, w123946 (W i 0)) → W.det ≠ 0 →
  J * W = W * w683382 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : w427199 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, w123946 (Λ a)) ∧ ∀ i j, w123946 ((W * w683382 1 0 P) i j)

abbrev v083616 {n : ℕ} (α : w427199 n ℚ) : w427199 n ℂ := α.map Rat.cast
def w387423 (D : w063846) (q : ℕ) (α : w427199 D.n ℚ) : Prop := w802580 D q α ∧ w802580 D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, w776185 D x a) → α *ᵥ a = a
def w033972 : Prop := ∀ (D : w063846) y, D.w296332 y → (∀ i j, w123946 (D.v132842 y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, w387423 D q g ∧ v481252 D g y = y ∧ ∀ i j,
      O.valuation ((v083616 g * (D.v132842 y).map σ : w427199 D.n ℂ) i j) < 1 ∧ ((1 - (D.v132842 y).map σ) * v083616 g⁻¹ : w427199 D.n ℂ) i j ∈ O
def w192675 : Prop := ∀ (D : w063846) y, D.w296332 y → ∃ g, D.v463352 D g ∧ v481252 D g y = y ∧ ⨆ μ, Module.End.eigenspace (v083616 g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → v083616 g *ᵥ v = μ • v → O.valuation μ = γ

def w865193 : Prop := ∀ (D : w063846) (q : ℕ), 0 < q → ∃ T : Finset (w427199 D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, w387423 D q t) ∧
  ∀ α, w387423 D q α → (∃ t ∈ T, ∃ δ ∈ D.w499190 3, α = w430843 δ * t) ∧ ∀ γ ∈ D.w499190 3, w387423 D q (α * w430843 γ)
def w510712 : Prop := ∀ (D : w063846) (C : D.v410370) σ x x' u y y' v α β q, C.w180751 σ x x' u → C.w180751 σ y y' v → w502244 u v α β → D.v463352 D β →
  w387423 D q α → w387423 D q β
variable {D : w063846}
structure w435135 (C : D.v410370) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (w427199 D.n ℚ)) {m : ℕ} (b : w427199 D.n ℚ → Fin m → w295602 D.n ℝ → ℂ) : Prop where
  w269440 : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, w387423 D q α ∧ ∀ a, b α a ∈ D.w414667
  w754151 : ∀ α ∈ 𝒜, ∀ γ ∈ D.w499190 3, α * w430843 γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (w430843 γ * α) a x = b α a x ∧
    ∀ i, b α a (v089970 γ x) * C.θ 3 x i ^ j = b (α * w430843 γ) a x * C.θ 3 (v089970 γ x) i ^ j
  w670872 : ∀ σ x x' u, σ ζ = ζ → C.w180751 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.w180751 σ y y' v ∧ w502244 u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, w153745 p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (w059768 (w810138.F.v343061 (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.w499190 3, β = w430843 δ * α
  core : ∀ w : w427199 D.n ℤ, IsCoprime w.det q → (∀ a, w217210 q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, w776185 D x (w684624 a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * w430135 w = w430135 s * α) → w217210 l w 1
def w919173 : Prop := ∀ (D : w063846) (C : D.v410370) ζ l q j Y 𝒜 m (b : _ → Fin m → _), w435135 C ζ l q j Y 𝒜 b → Nonempty (w046264 C ζ m l Y)

def v728589 (α : w427199 D.n ℚ) (k : ℕ) (f : w295602 D.n ℝ → ℂ) (x : w295602 D.n ℝ) : ℂ := f (v481252 D α x) / D.w825404 (v083616 α) x ^ k
def w051868 : Prop := ∀ (D : w063846) (c : w122178 D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : w580425 A c.N) (τ : w902096 D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → w902096 D) (w : w902096 D), w.1 = v778588 c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.w874362 fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.v463352 D g → v481252 D g y = y → ∃ ψ, R.Sub ψ (G * v083616 g * B) ∧
    ∀ k (f f' : w902096 D), f'.1 = v728589 g k f.1 → e ^ k * τ f' = (G * v083616 g * B).det ^ k • ψ (e ^ k * τ f)
def w190434 : Prop := ∀ (D : w063846) (M k j : ℕ) (κ : Type) (θ : w295602 D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), v568754.w654877 D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.w414667, f = D.X.restrict F ∧ ∀ γ ∈ D.w499190 M, D.X.restrict (w964983.v276258 D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ w524790 j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.v410370) (c : w122178 D) (k : ℕ)
abbrev w529675 := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def w456816 (i : Fin (C.r 3)) (x : w295602 D.n ℝ) : ℂ := C.θ 3 x i
def w128421 (α : w427199 D.n ℚ) (a : w529675 C c) (x : w295602 D.n ℝ) : ℂ :=
  v778588 c (Function.update (w456816 C ∘ a.1) a.2.1 (v728589 α k (w456816 C a.2.2))) x * v778588 c (w456816 C ∘ a.1) x ^ (k - 1)
def w486039 (ζ z : ℂ) : Prop := w182391 C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.v463352 D α → D.v463352 D β → 0 < M →
  (∀ x x', C.w202300 σ u M x x' → ∃ v, C.w180751 σ (v481252 D α x) (v481252 D β x') v) → ∀ x x', C.w202300 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, w456816 C i x' = s * σ (w456816 C i x) ∧ v728589 β k (w456816 C i) x' = s * σ (v728589 α k (w456816 C i) x)) ∧
    ∀ a, z * w128421 C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * w128421 C c k α a x)
end
def w592139 (P : ∀ (D : w063846) (_ : D.v410370) (_ : w122178 D), ℕ → Prop) : Prop := ∀ D C c k, v568754.w654877 D 3 (C.θ 3) k → P D C c k
def w562011 : Prop := w592139 fun _ C c k => ∃ ζ z, w486039 C c k ζ z
def w989057 : Prop := w592139 fun D C c k => ∀ α, D.v463352 D α → ∀ a, w128421 C c k α a ∈ D.w414667 ∧ ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X,
  w128421 C c k (w430843 γ * α) a x = w128421 C c k α a x ∧ w128421 C c k (α * w430843 γ) a x = w964983.v276258 D γ (k * ((c.N + 1) * k + 1)) (w128421 C c k α a) x
def w973852 : Prop := w592139 fun D C c k => ∀ q α β, w387423 D q α → w387423 D q β → ∀ x ∈ D.X, (∀ a, w128421 C c k α a x = w128421 C c k β a x) →
  ∃ δ ∈ D.w499190 3, β = w430843 δ * α
def w332746 : Prop := w592139 fun D C c k => ∀ ζ z y, w486039 C c k ζ z → D.w296332 y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : w580425 A c.N)
  (τ : w902096 D →ₐ[ℂ] A) (e : A) (K : w870640) (c₀ : ℕ) (t : Fin (C.r 3) → w902096 D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = w456816 C i) ∧ (∃ I, R.ev (R.w874362 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → w117227 K (R.w515110 (fun i => e * τ (t i)) M ∪ R.w515110 (fun f : {f : w902096 D // ∃ g a, w802580 D q g ∧ v481252 D g y = y ∧
    f.1 = z • w128421 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def w933428 : Prop := w592139 fun D C c k => ∀ ζ z y, w486039 C c k ζ z → D.w296332 y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  w153745 p ((q + 2) ^ c₀) ∧ w524790 ((c.N + 1) * k + 1) p ∧ ∀ g, w387423 D q g → v481252 D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (w059768 (C.θ 3 x)) (n * (z * w128421 C c k g a x)) = 0
def w120796 : Prop := N.w722121 → F.w249175 → F.w311857 → F.w982208 → w964983.w388141 → w964983.w731612 → w846463 → w475849 → w865193 → w190434 → w989057 → w332746 → w933428
def w582107 : Prop := F.w249175 → F.w406020 → v783488.w832119 → w964983.w731612 → w234091.v132643 → w234091.w516496 → w234091.w678707 → w811879 → w033972 → w865193 → w510712 → w919173 → w562011 → w989057 → w973852 → w933428 →
  ∀ S, w084010 S
end w581521.w624951
