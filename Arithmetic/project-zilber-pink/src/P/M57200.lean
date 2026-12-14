import P.M20876
import P.M47845
import P.M21339
import P.M76433
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798
open w581521.w964983 (v930430)

structure w027251 (g : w207321) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : w467740 g →* Matrix p p ℤ
  K : w541248 g → Matrix p p ℝ
  H : w541248 g → Matrix p p ℝ
  w464246 : w906474 ℝ K g.X ∧ w906474 ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, w069117 ℝ H v w = H v * w069117 ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (w283547 (ρ γ))ᵀ * H (w177209 γ v) * w283547 (ρ γ) = H v
  w609506 : ∀ β, AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, ∀ i j,
    |H (β u) i j| ≤ C * w927159 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * w927159 u ^ c
structure w122178 (D : w063846) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → w295602 D.n ℝ
  cd : w295602 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  w464246 : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  w499379 : ∀ γ, w323984 D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (v089970 γ (pt v))) Ω
def w371974 {D : w063846} (c : w122178 D) (M : ℕ) (a : D.w499190 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.w499190 M →* w427199 D.n ℤ)
    (w418446 w193074 : w427199 D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (v089970 γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, w418446.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ w193074.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def w714109 (P : ∀ (D : w063846) (M : ℕ) (g : w207321), (w541248 g → w295602 D.n ℝ) → (w467740 g → D.w499190 M) → (w427199 D.n ℂ → v460876 g ℂ) → Prop) : Prop :=
  ∀ (D : w063846) (c : w122178 D) (M : ℕ) a ρ w418446 w193074 h₁ h₂, w371974 c M a ρ w418446 w193074 →
    P D M ⟨Fin c.N, Fin D.n, D.w499190 M, c.Ω, a, ρ, w418446, w193074, D.v132842 D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure v174850 (D : w063846) (B : Set (w295602 D.n ℝ)) (Γ : Set (w473129 D.n)) (U : w508236 D.n) : Prop where
  w983705 : ∀ y ∈ B, D.v970510 U y ∧ B ⊆ D.v460018 U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → w473129 D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : w427199 D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def w832119 : Prop := ∀ D : w063846, ∃ c : w122178 D, ∀ M, ∃ a ρ w418446 w193074, w371974 c M a ρ w418446 w193074 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ w193074 * w418446 = 1 ∧ D.v132842 D.y₀ * D.v132842 D.y₀ = D.v132842 D.y₀
def w774911 : Prop := w383021 → Lie.w725101 → Lie.w264051 → w832119
def w369628 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) Γ,
  w925139 h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : w027251 g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def w740106 : Prop := w383021 → v575289 → w989819 → w872626 → w943318 → w369628
def w511764 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) Γ,
  w925139 h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : w027251 g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (w467740 g)) (c : w467740 g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (w283547 (R.ρ γ) * b * w283547 (R.ρ γ⁻¹) - b)
def w074492 : Prop := w383021 → w851666 → w369628 → w511764
def w424230 : Prop := w714109 fun D _ g pt π _ => ∃ R : w027251 g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def w031242 : Prop := w964983.w615300 → w424230
def w776300 : Prop := w714109 fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) Γ, w925139 h S Γ → IsConnected S → ∃ U, v174850 D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def w207249 : Prop := w943318 → w511764 → w424230 → w776300
def w424917 : Prop := w714109 fun D _ g pt π ι => ∀ B (Γ : Subgroup (w467740 g)) U 𝔥 (E : Submodule ℂ (v460876 g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  v174850 D B ((fun γ => (π γ).1) '' Γ) U → w598045 𝔥 → (∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.w457948 U (pt v) ≤ Module.finrank ℂ E
def w041642 : Prop := ∀ (D : w063846) U y t₀, D.w676963 y → t₀ ∈ ball (0 : ℂ) 1 → D.w496948 U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.v460018 U (y t₀)) →
  D.w496948 U (y 0) ∧ D.w457948 U (y 0) = D.w457948 U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.v460018 U (y 0)
def v824674 : Prop := ∀ (D : w063846) (c : w122178 D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.w414667) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.w750543 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def w407681 : Prop := w005369 → Lie.w725101 → w964983.w731612 → v824674
def w580855 : Prop := ∀ (D : w063846) (c : w122178 D) (M k : ℕ) (f : Fin (c.N + 1) → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 M k (f i)) →
  D.w387038 M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def w022447 : Prop := N.w722121 → N.w781405 → N.w943397 → F.w249175 → w964983.w731612 → v824674 → w580855
def w803620 : Prop := w714109 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : w369767 g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' w370598 D.X θ 𝒰 ∧
    (U.x = fun v => w719675 θ c₀ 𝒰 (pt v)) ∧ v405171 U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, w067645 U P) ∧
    ∀ v ∈ U.Ω, ∃ f : w612121 g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def w676741 : Prop := w648325 → w640159 → v824674 → w803620
def w809032 : Prop := ∀ (g : w207321) (m : Type) [Fintype m] (U : w369767 g m) P (f : w612121 g → m), w067645 U P →
  ∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def w964445 : Prop := w827647 → w028416 → w809032
def w911734 : Prop := w714109 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯 (U : w369767 g (Option κ)) P c₀
  (f : w612121 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → w067645 U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = w810138.F.v343061 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : w591428 U v1, C.f = fun p => some (f p)
def w468407 : Prop := w383021 → w851666 → w314287 → N.w722121 → N.w781405 → w964983.w658972 → v824674 → w580855 → w809032 → w911734
def w834761 : Prop := w832119 → w502376 → w447469 → w518247 → w811879 → w776300 → w424917 → w041642 → w803620 → w911734 → w468798
def w553124 : Prop := w832119 → v824674 → w640159 → w279442 → w827647 → w776300 → w803620 → v286093
def w220525 : Prop := F.w249175 → w964983.w418758 → w288750

end w581521.v783488
