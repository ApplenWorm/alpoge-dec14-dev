import P.M65533
import P.M57200
import P.M91580
set_option autoImplicit false
noncomputable section
namespace w581521.w240050
open Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def w269440 (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def w636601 (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (w269440 V) F
def w626627 (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (w636601 V w F p) = w636601 V (w.map τ) F' p'
def w727035 (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, w269440 V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def w572055 (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure w151962 (D : w063846) extends v783488.w122178 D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  w085426 : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : w063846} (K : w151962 D)
def w151962.V (x : ℂ × w295602 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.v132842 D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def w151962.hat (k : ℕ) (f : w585939 D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def w151962.w614456 (k : ℕ) (x : w295602 D.n ℂ) (f : w585939 D) : w585939 D := fun y => w269440 K.V (0, x) (K.hat k f) (1, K.cd y)
def w773707.τ (c : w773707 D) (x : ℂ × w295602 D.n ℂ) : ℂ × w295602 D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def w151962.G (c : w773707 D) := w626627 K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def w151962.J (c : w773707 D) (k : ℕ) (f f' : w585939 D) : Prop := K.G c (K.hat k f) (K.hat k f')
def w151962.w031389 (c : w773707 D) {κ : Type} (k : ℕ) (θ θ' : w295602 D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def w151962.lam (c : w773707 D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def v481252 (h : w427199 D.n ℂ) (y : w295602 D.n ℝ) : w295602 D.n ℝ := Classical.epsilon (N.w165337 D h y)
def w367446 (h : w427199 D.n ℂ) (k : ℕ) (f : w585939 D) : w585939 D := fun y => f (v481252 D h y) / D.w825404 h y ^ k
def w113903 {κ : Type} (g : w427199 D.n ℚ) (k : ℕ) (f : w295602 D.n ℝ → κ → ℂ) (y : w295602 D.n ℝ) (i : κ) : ℂ := v276258 D (w343542 g) k (f · i) y
def v083616 (g : w427199 D.n ℚ) : w427199 D.n ℂ := (w343542 g).map ofReal
def v514832 (k : ℕ) (G : w295602 D.n ℝ → w427199 D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.w414667) ∧ ∀ y ∈ D.X,
  (1 - D.v132842 y) * G y * D.v132842 D.y₀ = 0 ∧ ∀ γ ∈ D.w499190 3, G (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • (v930430 D γ * G y)
def v522024 (S : Set (w295602 D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def v297605 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) (x : w295602 D.n ℚ) : Prop := w872068 D α ∧ w343542 α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def w914087 (P : ∀ {D : w063846} (_ : w151962 D) (_ : ℕ) {r : ℕ}, (w295602 D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : w063846) K k r θ, w053045 (D := D) 3 k θ → @P D K k r θ

def w367718 : Prop := w572055 fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ w626627 V σ τ p p' a.1 a.2) ∧
  (∀ a, w626627 V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', w626627 V σ τ p p' F F' → (∀ x, w626627 V σ τ p p' (w269440 V x F) (w269440 V (τ x) F')) ∧
    (F p ≠ 0 → w626627 V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → w626627 V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, w269440 V x a.1 =ᶠ[𝓝 p] b.1 ∧ w269440 V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, w626627 V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → w626627 V (.refl ℂ) τ p p' (F ∘ Φ) F
def w563564 : Prop := w572055 fun {_ ι} _ _ V => ∀ p F, w727035 V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → w636601 V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (w636601 V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def w599659 : Prop := ∀ D, Nonempty (w151962 D)
def w950512 : Prop := ∀ (D : w063846) (K : w151962 D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → w269440 K.V x (w269440 K.V z F) p - w269440 K.V z (w269440 K.V x F) p = -w269440 K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.w414667, K.w614456 k x f ∈ D.w414667) ∧ ∀ y ∈ D.X, (∀ g, D.w825404 g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.v132842 y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (w608761 D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (w608761 D f y → ∀ x,
      w269440 K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.w614456 k x.2 f))
def w650551 : Prop := ∀ (D : w063846) (K : w151962 D) h, N.v298013 D h → ∀ y ∈ D.X, ∀ y', N.w165337 D h y y' → v481252 D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.v298013 D a.1 → N.w165337 D a.1 a.2 (v481252 D a.1 a.2) ∧ v481252 D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : w427199 D.n ℂ × w295602 D.n ℝ => D.w825404 a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.w825404 h y)) ∧
  ∀ k f, w608761 D f y' → w608761 D (w367446 D h k f) y ∧ ∀ x, K.w614456 k x (w367446 D h k f) y = w367446 D h k (K.w614456 k (h *ᵥ x) f) y
def w410158 : Prop := ∀ (D : w063846) (K : w151962 D) (c : w773707 D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.v132842 c.y * ad D.L ℂ x).trace = (D.v132842 c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → w608761 D f c.y ∧ w608761 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : w295602 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.w031389 c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : w773707 D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : w773707 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : w773707 D, d.y = c.y' → ∃ e : w773707 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.w165337 D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    w608761 D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • w367446 D c.h k f') ∧
  ∀ h, N.v298013 D h → ∀ y ∈ D.X, ∀ y', N.w165337 D h y y' → ∃ d : w773707 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def w348088 : Prop := ∀ (D : w063846) e, w705121 D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : w773707 D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → v481252 D h y = v481252 D h' y ∧ D.w825404 h y = D.w825404 h' y) ∧
    ∀ h, N.v298013 D h → (∀ᶠ x in 𝓝[D.X] y, N.w165337 D h x x) → h * e.map ofReal = e.map ofReal
def w291498 : Prop := ∀ (D : w063846) f, (D.w750543 f ↔ ∀ y ∈ D.X, w608761 D f y) ∧ (∀ y ∈ D.X, w608761 D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, w608761 D f x) ∧ ∀ g, w608761 D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, v522024 D S → IsPreconnected S → (∀ y ∈ S, w608761 D f y ∧ w608761 D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def w094337 : Prop := w914087 fun {D} _ k {r} θ => (∀ j f, (w879198 D (k * j) f → ∀ g, w872068 D g → w879198 D (k * j) (v276258 D (w343542 g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.w750543 f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → w879198 D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D), (∀ i, w879198 D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : w585939 D)
    (𝒪 : Finset (w473129 D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    w879198 D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.w499190 3) ∧ Set.InjOn (w964983.v276258 D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.w499190 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, w964983.v276258 D γ (k * j₁) f₁ x = w964983.v276258 D β (k * j₁) f₁ x ∧
      ∀ i, w964983.v276258 D γ (k * j i) (f i) x = w964983.v276258 D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * w964983.v276258 D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def w777587 : Prop := w914087 fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (w295602 D.n ℝ → w427199 D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, v514832 D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, v514832 D (k * m) G →
  let H := fun j (f : w585939 D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.w614456 k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.w614456 (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', v514832 D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def w682469 : Prop := w914087 fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, w879198 D (k * j) f → w727035 K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, v514832 D (k * j) G → ∀ a b, w727035 K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def w775187 : Prop := ∀ (D : w063846) (K : w151962 D) k f, ∀ y ∈ D.X, w727035 K.V (1, K.cd y) (K.hat k f) → (∀ c : w773707 D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : w773707 D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → w773707 D, (∀ᶠ σ in w962180, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) w962180 (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in w962180, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, w608761 D (f' σ) x) ∧ TendstoUniformlyOn f' f w962180 O
def w151962.v795964 {D : w063846} (K : w151962 D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def w920562 : Prop := ∀ (D : w063846) (K : w151962 D) (c : w773707 D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.v795964 p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.v795964 · i a) fun p => (c.h⁻¹ * K.v795964 p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def w830746 : Prop := w914087 fun {D} K k {_} θ => ∀ (c : w773707 D) θ' m G (G' : w295602 D.n ℝ → w427199 D.n ℂ) S, v514832 D (k * m) G → K.w031389 c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → v522024 D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, w608761 D (θ' · i) x) ∧ ∀ a b, w608761 D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, w478944 (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → w478944 (θ' x) (c.σ ∘ θ y) → ∃ d : w773707 D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.w031389 d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def w584885 : Prop := w914087 fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def w747509 : Prop := w914087 fun {D} K k {_} θ => ∀ e (c d : w773707 D) θ', w705121 D e → K.w031389 c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.w031389 d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.w499190 3, d.y = v089970 β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * v930430 D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (w964983.v276258 D β (k * j) f) f'
def w588642 {D : w063846} (K : w151962 D) (k : ℕ) {r : ℕ} (θ θ' : w295602 D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : w295602 D.n ℝ) (d : w773707 D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.w031389 d k θ θ'
def w705571 : Prop := w914087 fun {D} K k {_} θ => ∀ (c : w773707 D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D), v522024 D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, w588642 K k θ θ' c.σ x d) → c.y' ∈ S → K.w031389 c k θ θ' → (∀ i, w879198 D (k * j i) (f i)) →
  ∃ f' : ι → w585939 D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, w588642 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def w111948 : Prop := w914087 fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, w588642 K k θ θ' σ x d) → ∀ x d x' d',
  w588642 K k θ θ' σ x d → w588642 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end w581521.w240050
