import Mathlib
import P.M67464
import P.M88753
import P.M84265
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def w840301 (U : w369767 G m) (β : ℂ → w541248 G) : Prop := AnalyticOnNhd ℂ β v017302 ∧ Set.MapsTo β v017302 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ v017302, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def w733139 (U : w369767 G m) (φ : w541248 G → ℂ) : Prop := ∀ β, w840301 U β → w623612 fun u => φ (β u)
def w067645 (U : w369767 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def v405171 (U : w369767 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = w177209 γ v
structure w832396 (U : w369767 (g + r) m) : Prop where
  w462907 : ∀ γ ∈ U.Γ, w419489 γ ∧ (w217070 4 (w769232 γ.1) 1 ∨ w217070 4 (w769232 γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ w982834 g r
  w609506 : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(w833695 (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : v405171 U
  conn : IsPreconnected U.Ω
structure v359527 (U : w369767 G m) {v1 : w541248 G} (C : w591428 U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.w517287 (w177209 γ v) = ε • (w154094 ℂ γ * C.w517287 v)
  w050328 : ∀ i j, w733139 U fun v => C.w517287 v i j
  w074208 : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def w679305 (g r : ℕ) : Set (w541248 (g + r)) := {v | sym v ∈ w982834 g r}
def w864329 (v : w541248 (g + r)) (X : ℝ) : Prop := w810138.w468798.w117227 (w074208 (v918804 (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(w833695 (sym v) i j).im| ≤ X
def w245315 (F : w541248 (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (w679305 g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ w679305 g r, ∀ X : ℝ, 1 ≤ X → w864329 v X → ‖F v‖ ≤ C * X ^ n
def w370598 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def w719675 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.v343061 θ c₀ T)
def w524132 {M : ℕ} (𝒯 : Finset (Finset (w529675 g M))) (𝒰 : Finset (w247873 g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def w976647 {M : ℕ} (U : w369767 (g + r) (Option (w247873 g r M))) (c₀ : w247873 g r M) (𝒰 : Finset (w247873 g r M)) : Prop :=
  U.Γ = w457624 g r M ∧ U.Ω = sym ⁻¹' w370598 (w982834 g r) (co M) 𝒰 ∧ U.x = fun v => w719675 (co M) c₀ 𝒰 (sym v)
structure w122178 (g r M L : ℕ) (c₀ : w247873 g r M) where
  n : ℕ
  U : w369767 (g + r) (Fin n)
  v1 : w541248 (g + r)
  C : w591428 U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : w247873 g r M → Fin n
  mu : w832396 U
  full : v359527 U C
  w131620 : w067645 U P
  w868153 : U.Γ = w457624 g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.v343061 (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def w028416 : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 G m) (Q : w273579 d (m ⊕ e))
  (S : Set (w052118 G d e)) β, (∀ p ∈ S, w897359 U Q p.1 p.2) → Lift Q.h S β →
    w840301 U (fun u => (β u).2.1) ∧ ∀ j, w623612 fun u => (β u).2.2 j
def w648325 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def w640159 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.w357546 θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ w370598 X θ 𝒰 ∧ MvPolynomial.eval (w719675 θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, w478944 (θ T) x) →
    ∀ W, F.w989219 X (F.w357546 θ) W → (W ∩ w370598 X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ w719675 θ c₀ 𝒰 '' w370598 X θ 𝒰 ∧
      ∀ T ∈ w370598 X θ 𝒰, (w719675 θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def v193248 : Prop := ∀ g r : ℕ, IsOpen (w679305 g r) ∧ Convex ℝ (w679305 g r) ∧ ∃ 𝓗 : Subalgebra ℂ (w541248 (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ w245315 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : w541248 g → ℂ, w666512 F → (fun v => F (w074208 (v918804 (sym v)))) ∈ 𝓗
def w192279 : Prop := w710860 → w228282.w971503 → v193248
def w673566 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → (∀ c₀, ∀ v ∈ w679305 g r, co M (sym v) c₀ ≠ 0 → ∃ f : w612121 (g + r) → w247873 g r M,
    Function.Injective (fderiv ℂ (fun y p => F.v343061 (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, w524132 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : w369767 (g + r) (Option (w247873 g r M)), w976647 U c₀ 𝒰 ∧ w832396 U ∧ (U.Ω.Nonempty → ∃ P, w067645 U P)
def w353521 : Prop := v972529 → w867821 → w907858 → w781981 → w008834 → w490032 → w701186 → w473844 → w648325 → w640159 → v193248 → w673566
def w231195 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ w624951 g, ∀ X : ℝ, 1 ≤ X → w810138.w468798.w117227 v X →
  ‖w814753 M (sym v)‖⁻¹ ≤ C * X ^ n
def w941644 : Prop := w810138.v011509 → w153466 → w490032 → w231195
def w697855 : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : w369767 (g + r) m), w832396 U → ∀ β, w840301 U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → w864329 (β u) (C * Real.exp (C * u.im))
def w108531 : Prop := w907858 → w530718 → w697855
def w158082 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) P (f : w612121 G → m), w067645 U P → IsPreconnected U.Ω →
  (∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v) → w733139 U φ → w073487 U.Ω (fun v p => U.x v (f p)) φ
def w600251 : Prop := w971535 → w006284 → w218678 → w810138.w468798.v739701 → w459039 → w367924 → w931733 → w028416 → w424354 → w158082
def w423427 : Prop := ∀ g r M c 𝒯, w767388 g M c 𝒯 → ∀ 𝒰, w524132 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : w369767 (g + r) (Option (w247873 g r M)),
  w976647 U c₀ 𝒰 → w832396 U → ∃ 𝓜 : Subalgebra ℂ (w541248 (g + r) → ℂ), (∀ F, w245315 F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, w733139 U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : w612121 (g + r) → w247873 g r M), w067645 U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → w833607 U (fun p => some (f p)) 𝓜
def w360129 : Prop := w228282.w971503 → w648325 → v193248 → w231195 → w697855 → w158082 → w423427
def w036453 : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ w624951 g, ∃ y : Fin g → w529675 g M,
    (of fun j a => w901389 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : w467740 g) (ε : ℤ), ε = 1 ∨ ε = -1 → w217070 (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ w624951 g, ∀ c₀ c : w529675 g M,
    w814753 M (sym v) c₀ • w901389 (sym (w177209 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * w814753 M (sym (w177209 γ v)) c₀) • (den γ.1 (sym v) *ᵥ w901389 (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def w603228 : Prop := w811979 → w806478 → w585534 → w438868 → w036453
def w310518 {g r : ℕ} (M : ℕ) (c₀ : w529675 g M) (y : Fin g → w529675 g M) (c : Fin r → w529675 g M) (v : w541248 (g + r)) : w300491 (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => w901389 (v918804 (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / w814753 M (v918804 (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.v343061 (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (w074208 (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def w564311 : Prop := ∀ g r M L c 𝒯, w767388 g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → w529675 g M),
  (∀ γ ∈ w457624 g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ w679305 g r, w814753 M (v918804 (sym v)) c₀ ≠ 0 →
    w310518 M c₀ y k (w177209 γ v) = ε • (den γ.1 (sym v) * w310518 M c₀ y k v)) ∧
  (∀ v ∈ w679305 g r, w814753 M (v918804 (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => w901389 (v918804 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (w310518 M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ w457624 g r L, ∀ v ∈ w679305 g r,
    w814753 M (v918804 (sym (w177209 γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * w814753 M (v918804 (sym v)) c₀ ^ (2 * n)
def w451056 : Prop := v972529 → w867821 → w907858 → w490032 → w639729 → w228282.w971503 → w701186 → v193248 → w036453 → w564311
def w755621 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) (f : w612121 G → m) 𝓜, w833607 U f 𝓜 →
  ∀ (W : w541248 G → w300491 G) (ι : w541248 G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (w177209 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (w177209 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (w177209 γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : w591428 U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.w517287 v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (w177209 γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.w517287 (w177209 γ v) = ε • (w154094 ℂ γ * C.w517287 v)
def w882964 : Prop := w490032 → w639729 → w314287 → w755621
def w613173 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : w369767 G m) (δ : w541248 G → ℂ) (ψ : w541248 G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (w177209 γ v) = δ v ∧ ψ (w177209 γ v) = ψ v) →
    ∃ U' : w369767 G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def w005369 : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def w930417 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) v1 (C : w591428 U v1) (δ : w541248 G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → w073487 C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (w177209 γ v) = δ v ∧ ∀ k, C.B k (w177209 γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : w369767 G (Fin n)) (C' : w591428 U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.w517287 = C.w517287 ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def w210268 : Prop := w314287 → w613173 → w930417
def w659764 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : w369767 G m) (f : w612121 G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, w067645 U P
def w232911 : Prop := w666576 → w218678 → w367924 → w659764
def w510082 : Prop := ∀ g, w143928 fun M => ∀ r (c₀ : w247873 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (w122178 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ w679305 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def w535675 : Prop := w101002 → w228282.w971503 → w701186 → w964836 → v193248 → w673566 → w423427 → w036453 → w564311 → w755621 → w930417 → w659764 → w510082

end w228282.w468798
