import P.M30598
import P.M43741
import P.M38281

set_option autoImplicit false
noncomputable section
namespace w957154.T
open MvPolynomial MeasureTheory Filter Topology Classical w848704 w957154.A IntermediateField
open w955610 (w001567 v159054 v343061)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def w678707 : Prop := ∀ A : w574571, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : w915899 d), 2 ≤ d → ∀ x ∈ w142202 C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (v674267 A C x)) ∧ 0 ≤ v674267 A C x ∧ v674267 A C (ev C.F x) = d * v674267 A C x ∧ ∀ c : ℂ, c ≠ 0 → v674267 A C (c • x) = v674267 A C x
def w869592 : Prop := ∀ (A : w289605) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def w896348 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) N (t : Fin N → v921748 ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ v658437 (t ^ (1 + Q * j)) (w142202 p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def w013658 : Prop := ∀ (A : w574571) (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) N (t : Fin N → v921748 ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ v658437 t (w142202 p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def w547508 : Prop := w261321 → w370465 → w678707 → w869592 → w896348 → w013658
def w527820 : Prop := ∀ (A : w574571) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → v921748 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (w001567 ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def w134512 : Prop := w261321 → w370465 → w678707 → w013658 → w527820
def w846962 : Prop := w527820 → w093517

def v508713 : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (v921748 ι), p.IsPrime → (∃ r, v973332 p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), w001567 ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (v921748 ι)) r r', v973332 p r → v973332 q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), v973332 (w001567 ℂ y) r ↔ v159054 ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (w851393 S T → v159054 ℂ T ≤ v159054 ℂ S) ∧ v159054 ℂ (S ∪ T) ≤ v159054 ℂ S + v159054 ℂ T ∧ (∀ U, w851393 S T → w851393 (S ∪ T) U → w851393 S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → v159054 ℂ (S ∪ Set.range y) = v159054 ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ w851393 (S ∪ y '' J) (Set.range y)
def w256031 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → v921748 ι) (f g : v921748 ι), aeval y g ≠ 0 → ∀ U ∈ gen (w001567 ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → w851393 (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def w240745 : Prop := ∀ (A : w574571) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (v921748 ι)) (s : κ → v921748 ι) o, s o = 1 → (∀ a, {x ∈ w142202 J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ w142202 J, A.h (ev (w255389 ι) x) ≤ c * A.h (ev s x) + c
def w783279 : Prop := w261321 → w370465 → w527224 → w648548 → w892165 → w678707 → v508713 → w256031 → w240745
def w585368 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (v921748 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, v973332 p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ w142202 p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def w927200 {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (v921748 ι)) (α : κ → v921748 ι) (β : κ' → v921748 ι) : Prop := ∃ c : ℝ, ∀ x ∈ w142202 p, ‖ev α x‖ ≤ c * ‖ev β x‖
def w437480 : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (v921748 ι)) (α : κ → v921748 ι) (β : κ' → v921748 ι), p.IsPrime →
  (∀ T ∈ gen p, w142202 p ⊆ closure T) ∧ ∀ τ, w927200 p α β ↔ w927200 (w317241 τ p) (w731930 τ α) (w731930 τ β)
def w565434 : Prop := ∀ (A : w574571) (ι : Type) [Fintype ι] n (p : Ideal (v921748 ι)) 𝓕 μ (α β : ℕ → Fin n → v921748 ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → w085283 A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (w731930 τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (w731930 τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (w731930 τ (β l)) z‖
def w815444 : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), w851393 (Set.range a) {f} → ∃ χ : Polynomial (v921748 κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : v921748 κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (w001567 ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (w001567 ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def w851219 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def w693970 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def w831040 : Prop := Z.w572055 fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.w151962 Y D γ
def v675595 : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), w483981 q → (∀ v ≠ 0, 0 < w292380 q v) → K.w236753 Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.w499190 q z = h
def w153551 : Prop := K.v783589 fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.w392675 (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.w392675 (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def w073563 : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def w459012 : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  w483981 k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def w175945 : Prop := w073563 → w459012
def w662214 : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def w240200 : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def w637769 : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def w584435 (x : ι → Ω) : Ideal (v921748 ι) := ⨅ a : Ω, w001567 ℂ (a • x)
def w452174 (x : ι → Ω) (c : κ → Ω) : Ideal (v921748 (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), w001567 ℂ (Sum.elim (a • x) (b • c))
def v904517 (x : ι → Ω) : Set (ι → ℂ) := {y ∈ w142202 (w584435 x) | y ≠ 0}
def w084172 (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ w142202 (w452174 x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def v858917 (F : ι → v921748 ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def w914087 (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def w806130 : Prop := w914087 fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ w452174 x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ w001567 ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = w452174 x c ∧ w001567 ℂ (a • e ∘ x) = w584435 x ∧ w001567 ℂ (b • e ∘ c) = w584435 c ∧
    v159054 ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = v159054 ℂ (v343061 x ∪ v343061 c) + 2 ∧ v159054 ℂ (Set.range (a • e ∘ x)) = v159054 ℂ (v343061 x) + 1 ∧ v159054 ℂ (Set.range (b • e ∘ c)) = v159054 ℂ (v343061 c) + 1
def w239315 : Prop := w914087 fun {ι κ _ _ _ _ _} x c => ∃ g ∉ w452174 x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → w452174 x c ≤ w452174 x' c' → g ∉ w452174 x' c' →
  v159054 ℂ (v343061 x' ∪ v343061 c') + v159054 ℂ (v343061 c) ≤ v159054 ℂ (v343061 x ∪ v343061 c) + v159054 ℂ (v343061 c') ∧ v159054 ℂ (v343061 x' ∪ v343061 c') + v159054 ℂ (v343061 x) ≤ v159054 ℂ (v343061 x ∪ v343061 c) + v159054 ℂ (v343061 x')
def w083478 : Prop := v508713 → w806130 → w239315
def w584338 : Prop := ∀ d (C : w915899 d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ w001567 ℂ y → C.J ≤ w584435 y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • v858917 C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • v858917 C.F (a * n) y) ∧ v858917 C.F n y ≠ 0 ∧ C.J ≤ w001567 ℂ (v858917 C.F n y) ∧ w851393 (v343061 (v858917 C.F n y)) (v343061 y) ∧ w851393 (v343061 y) (v343061 (v858917 C.F n y)) ∧ ∀ a : Ω, v858917 C.F n (a • y) = a ^ d ^ n • v858917 C.F n y
def w834191 : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), w667230 S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ v904517 x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → w667230 (v904517 x) ∧ v159054 ℂ (v343061 x) + 1 = dim (v904517 x) ∧
  v973332 (w584435 x) (dim (v904517 x)) ∧ (∀ P, P ∈ w584435 x ↔ ∀ y ∈ v904517 x, eval y P = 0) ∧ (∀ S, w667230 S → (∀ e (P : v921748 _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → v904517 x = S) ∧
  (∀ d (f : w201436 ℂ N d) n, 2 ≤ d → f.v987712^[n] '' v904517 x = v904517 (v858917 f.F n x)) ∧ ∀ o, x o = 1 → w142202 (w001567 ℂ x) = {y ∈ v904517 x | y o = 1} ∧ ∀ T,
    (T ∈ gen (w001567 ℂ x) → v904517 x ⊆ closure (co T)) ∧ (w486858 (co T) (v904517 x) ↔ ∃ᶠ y in gen (w001567 ℂ x), y ∈ co T)
def w001338 : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), w052667 Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ w084172 x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → w052667 (w084172 x c) ∧
  v159054 ℂ (v343061 x ∪ v343061 c) + 2 = dim (w084172 x c) ∧ v973332 (w452174 x c) (dim (w084172 x c)) ∧ (∀ P, P ∈ w452174 x c ↔ ∀ y ∈ w084172 x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' w084172 x c = v904517 x ∧ (· ∘ Sum.inr) '' w084172 x c = v904517 c
end w957154.T
