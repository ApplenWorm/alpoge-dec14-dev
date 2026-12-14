import P.M91761
import P.M11924
import P.M61245

set_option autoImplicit false
noncomputable section
namespace w957154.T
open MvPolynomial MeasureTheory Filter Topology Classical w848704 w957154.A IntermediateField Metric
open w955610 (w001567 v159054 v343061)
open Complex (exp I)
open Module (finrank)
open Function (Injective)
open scoped ComplexOrder Matrix

abbrev w144888 {α β γ : Type} (x : α × β → γ) : α → β → γ := Function.curry x
def v511422 {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ} (v : (κ → ℂ) → Fin g → ℂ) (z : κ → ℂ) : Matrix κ (Fin g) ℂ := fun a i => fderiv ℂ v z (Pi.single a 1) i
section
variable {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B)
def w751243 : Set (Fin (M + 1) → ℂ) := {x | ∃ z, ∃ c : ℂ, x = c • w085426 H z}
def v424999 {R : Type} [Zero R] (J : Finset (Fin H.t)) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if ∀ j ∉ J, H.χ i j = 0 then x i else 0
def w857491 {R : Type} [Zero R] (m : Fin H.t → ℤ) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if H.χ i = m then x i else 0
def w553964 (j : Fin H.t) (x : Fin (M + 1) → ℂ) : ℝ := Real.log ‖w857491 H (Pi.single j 1) x‖ - Real.log ‖w857491 H 0 x‖
def w833697 (L : Submodule ℂ (V.V H)) : Prop := L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ w502884 H)
def w064963 (e : V.V H →ₗ[ℂ] V.V H) : Prop := ∀ l ∈ w502884 H, e l ∈ w502884 H
def w812906 (p : Ideal (v921748 (Fin (M + 1)))) (r : ℕ) : Prop := v973332 p r ∧ ∃ i, ∀ x ∈ w142202 p, x ∈ w751243 H ∧ x i = 1
def w878712 (o : V.V H) (p : Ideal (v921748 (Fin (M + 1)))) (k : Fin (M + 1)) : Set (Fin 3 × Fin (M + 1) → ℂ) :=
  {x | w144888 x ∈ w301269 H o ∧ w144888 x 0 ∈ w142202 p ∧ w144888 x 1 ∈ w142202 p ∧ x (2, k) = 1}
def w925012 {κ : Type} [Fintype κ] (U : Set (κ → ℂ)) (γ : (κ → ℂ) → Fin (M + 1) → ℂ) (v : (κ → ℂ) → V.V H) (a : (κ → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ v U ∧ AnalyticOnNhd ℂ a U ∧ ∀ z ∈ U, a z ≠ 0 ∧ γ z = a z • w085426 H (v z)
structure w536022 (A : w574571) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (x : Fin (M + 1) → Ω) (o : Fin (M + 1)) (e : Fin H.t → Fin (M + 1)) : Prop where
  ho : H.χ o = 0 ∧ x o = 1
  he : ∀ j, H.χ (e j) = Pi.single j 1 ∧ x (e j) ≠ 0
  sub : ∀ y ∈ w142202 (w001567 ℂ x), y ∈ B ∧ ((∀ j, y (e j) ≠ 0) → ∃ p, ∃ c : ℂ, y = c • H.Φ p)
  small : ∀ ε > 0, ∃ᶠ y in gen (w001567 ℂ x), v674267 A (v990159 θ) y < ε
end
abbrev v873229 (A : w574571) {M D : ℕ} (θ : w201436 ℂ M D) {ι : Type} (p : Ideal (v921748 ι)) (s : Fin (M + 1) → v921748 ι) := w942729 A p (fun _ : Unit => v990159 θ) fun _ => s
def w139441 (P : ∀ {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, v178736 θ B → Prop) : Prop := w301972 fun H => Std H → P H
def w741866 (P : ∀ {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B), w574571 → ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω],
    (Fin (M + 1) → Ω) → (Fin H.t → Fin (M + 1)) → Prop) : Prop :=
  w139441 fun H => ∀ A (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : _ → Ω) o e, w536022 H A x o e → P H A x e

def w340989 : Prop := w139441 fun H => Differentiable ℂ (w085426 H) ∧ (∀ z u, w857491 H 0 (H.Φ (z, u)) = w085426 H z ∧ ∀ j, w857491 H (Pi.single j 1) (H.Φ (z, u)) ≠ 0) ∧
  (∀ l ∈ w502884 H, ∃ b : V.V H →ᵃ[ℂ] ℂ, ∀ z, w085426 H (z + l) = exp (b z) • w085426 H z) ∧ (∀ z z' u (c : ℂ), w085426 H z' = c • w085426 H z → ∃ u', H.Φ (z', u') = c • H.Φ (z, u)) ∧
  (∃ Γ : Set ((V.V H × V.U H) →ᵃ[ℂ] V.V H × V.U H), Γ.Countable ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ Γ, p' = γ p) ∧
  w833697 H ⊤ ∧ ∀ L, w833697 H L → ∃ K ⊆ (L : Set _), IsCompact K ∧ ∀ v ∈ L, ∃ l ∈ w502884 H, v - l ∈ K
def w309929 : Prop := V.w731612 → w340989
def w726229 : Prop := w139441 fun {_ D θ _} H => (∀ z, ∃ c : ℂ, c ≠ 0 ∧ θ.v987712 (w085426 H z) = c • w085426 H (H.φ z)) ∧ ∀ A, let η := v674267 A (v990159 θ)
  (∀ J p, v424999 H J (H.Φ p) ≠ 0 ∧ η (v424999 H J (H.Φ p)) ≤ η (H.Φ p)) ∧ (∀ z, η (w085426 H (H.φ z)) = D * η (w085426 H z)) ∧ ∀ z u, η (w085426 H z) ≤ η (H.Φ (z, u)) ∧
    ∀ u', ((∀ j, IsOfFinOrder (exp (u j - u' j))) → η (H.Φ (z, u)) = η (H.Φ (z, u'))) ∧ ∀ j, A.h ![1, exp (u j - u' j)] ≤ η (H.Φ (z, u)) + η (H.Φ (z, u'))
def w388080 : Prop := w370465 → w678707 → V.w731612 → w726229
def w930970 : Prop := w139441 fun {_ D θ _} H => ∃ q, w483981 q ∧ (∀ z, w779923 θ.F D (w085426 H z) = q z) ∧ (∀ v ≠ 0, 0 < w292380 q v) ∧
  ∀ v, Bornology.IsBounded (Set.range (H.φ^[·] v)) → v = 0
def w436059 : Prop := w829697 → w022348 → V.w374916 → w340989 → w930970
def w068340 : Prop := w139441 fun {_ D _ _} H => ∃ (κ : V.V H → Fin H.t → ℝ) (c : ℝ), (∀ j, w483981 (κ · j)) ∧ ∀ z, κ (H.φ z) = (D : ℝ) • κ z ∧ κ (I • z) = κ z ∧
  ∀ u j, |w553964 H j (H.Φ (z, u)) - ((u j).re - κ z j)| ≤ c
def w492484 : Prop := w829697 → w022348 → V.w374916 → V.w731612 → w340989 → w068340
def w624149 : Prop := w139441 fun H => ∃ ω : V.V H →ₗ[ℝ] V.V H →ₗ[ℝ] ℝ, (∀ v w, ω (I • v) (I • w) = ω v w) ∧ (∀ v ≠ 0, ω v (I • v) ≠ 0) ∧ ∀ l ∈ w502884 H, ∀ l' ∈ w502884 H, ∃ n : ℤ, ω l l' = n
def w484322 : Prop := w829697 → w340989 → w930970 → w624149
def w260907 : Prop := w139441 fun {M _ _ _} H => ∀ r n (ψ : Fin n → (Fin r → ℂ) →ᵃ[ℂ] V.V H) (Λ : Set (Fin r → ℂ)), Submodule.span ℝ Λ = ⊤ → (∀ i, ∀ l ∈ Λ, (ψ i).linear l ∈ w502884 H) →
  (∀ v, (∀ i, (ψ i).linear v = 0) → v = 0) → v556251 Set.univ {x : Fin n × Fin (M + 1) → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * w085426 H (ψ i z) j}
def w449606 : Prop := w832119 → V.w705103 → w340989 → w260907
def w214240 : Prop := w139441 fun {M _ _ _} H => (∀ z₀ L, w833697 H L → v556251 Set.univ {x | ∃ v ∈ L, ∃ c : ℂ, x = c • w085426 H (z₀ + v)}) ∧ v556251 Set.univ (w751243 H) ∧ ∀ e e', w064963 H e → w064963 H e' →
  v556251 Set.univ {x : Fin 3 × Fin (M + 1) → ℂ | ∃ (z z' : _) (c : Fin 3 → ℂ), w144888 x = ![c 0 • w085426 H z, c 1 • w085426 H z', c 2 • w085426 H (e z - e' z')]}
def w886940 : Prop := w340989 → w260907 → w214240
def w596592 : Prop := V.w731612 → w662214 → w340989 → w726229 → w930970 → w214240 → w982116
def w110833 : Prop := w139441 fun {M D θ B} H => w534253 H → ∀ τ : v298013, ∃ (θ' : w201436 ℂ M D) (H' : v178736 θ' ((τ ∘ ·) '' B)) (o : _), θ'.F = w731930 τ θ.F ∧ Std H' ∧ w751243 H' = (τ ∘ ·) '' w751243 H ∧
  ∀ k, (w085426 H 0 k ≠ 0 → w085426 H' o k ≠ 0) ∧ ∀ p, p.IsPrime → w878712 H' o (w317241 τ p) k = (τ ∘ ·) '' w878712 H 0 p k
def w869446 : Prop := w896220 → v508713 → w340989 → w982116 → w110833
def w763814 : Prop := w139441 fun {M _ _ _} H => ∀ k (γ : (Fin k → ℂ) → Fin (M + 1) → ℂ) s, AnalyticAt ℂ γ s → γ s ≠ 0 → (∀ᶠ z in 𝓝 s, γ z ∈ w751243 H) → ∃ v a, ∃ U ∈ 𝓝 s, w925012 H U γ v a
def w844150 : Prop := V.w291498 → w340989 → w763814
def w296230 : Prop := w139441 fun {_ _ θ _} H => ∀ A, let η := fun z => v674267 A (v990159 θ) (w085426 H z)
  (∃ c ≥ (0 : ℝ), ∀ z z', η (z - z') ≤ c * (η z + η z')) ∧ ∀ e, w064963 H e → ∃ c ≥ (0 : ℝ), ∀ z, η (e z) ≤ c * η z + c
def w720195 : Prop := w370465 → v549765 → w678707 → w240745 → w340989 → w726229 → w214240 → w296230

def w544176 : Prop := w139441 fun {M D θ _} H => ∃ h : Matrix (Fin H.g) (Fin H.g) ℂ, h.PosDef ∧ Z.w572055 fun {ι _} k Y => ∀ (J : Type) [Fintype J] [Nonempty J] (s : J → Fin (M + 1) → v921748 ι)
  (U : Set (Fin k → ℂ)) γ (v : J → _) (a : J → _), let u := fun i z => w779923 θ.F D (ev (s i) z); (∀ i, Z.w435135 Y (u i) ∧ w925012 H U (ev (s i) ∘ γ) (v i) (a i)) → Z.w151962 Y U γ →
    let ρ := fun z => K.w392675 fun _ => ∑ i, v511422 (v i) z * h * (v511422 (v i) z)ᴴ; ContinuousOn ρ U ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ T ⊆ U, MeasurableSet T → (Z.w317680 Y fun (_ : Fin k) z => ∑ i, u i z) (γ '' T) = ∫⁻ z in T, .ofReal (ρ z)
def w669985 : Prop := w829697 → K.w076074 → K.w111551 → K.w218758 → K.w961900 → Z.w451202 → Z.w635875 → v675595 → w930970 → w544176
def w526541 : Prop := w159674 fun A _ _ _ _ _ p r C s => w524132 p (w401430 C s 0) → ∃ δ μ, w748890 (v657442 p (w401430 C s 0)) r δ ∧ w085283 A p (w942729 A p C s) μ
def w551463 : Prop := w329354 → w832396 → K.w018890 → K.w218758 → K.w961900 → w526541
def w455358 : Prop := w139441 fun {M _ θ _} H => w534253 H → w572055 fun ι _ p _ => ∀ A (s : Fin (M + 1) → v921748 ι) o μ, (∀ x ∈ w142202 p, ev s x ∈ w751243 H ∧ ev s x o = 1) → w524132 p s → (v873229 A θ p s).NeBot →
  w085283 A p (v873229 A θ p s) μ → ∀ᵐ τ ∂A.P, ∀ O, IsOpen O → (O ∩ w142202 (w317241 τ p)).Nonempty → μ τ O ≠ 0
def w159056 : Prop := w261321 → w896220 → w648548 → w710439 → w329354 → w885102 → Z.w412175 → v508713 → w831040 → w153551 → w340989 → w110833 → w763814 → w544176 → w455358
def w431526 : Prop := w139441 fun H => ∀ p r o k, w812906 H p r → w085426 H o k ≠ 0 → ∃ (c : Fin r → ℂ) (e : ℝ) (γ v a : _), 0 < e ∧ Z.w151962 (w142202 p) (ball c e) γ ∧ w925012 H (ball c e) γ v a ∧
  ∀ s ∈ ball c e, Injective (fderiv ℂ v s) ∧ ∀ s' ∈ ball c e, w085426 H (v s - v s' + o) k ≠ 0
def w973457 : Prop := w261321 → w831040 → w340989 → w763814 → w431526
def w229598 : Prop := w139441 fun {M _ _ _} H => ∀ p r o k, w812906 H p r → w085426 H o k ≠ 0 → ∃ (U : Set (Fin (r + r) → ℂ)) (Γ : _) (v : Fin 3 → _) (a : Fin 3 → _), K.w027524 U Γ (w878712 H o p k) ∧ IsConnected U ∧
  Set.InjOn Γ U ∧ (∀ z ∈ U, Injective (fderiv ℂ Γ z)) ∧ (∀ i, w925012 H U (fun z => w144888 (Γ z) i) (v i) (a i)) ∧
  (∃ z ∈ U, (v511422 (v 2) z).rank ≤ r ∧ ∀ ξ, ξ ᵥ* v511422 (v 0) z = 0 → ξ ᵥ* v511422 (v 1) z = 0 → ξ = 0) ∧ ∀ g : v921748 (Fin (M + 1) ⊕ Fin (M + 1)),
    (∀ z ∈ U, eval (Sum.elim (w144888 (Γ z) 0) (w144888 (Γ z) 1)) g = 0) → ∀ x ∈ w142202 p, ∀ x' ∈ w142202 p, eval (Sum.elim x x') g = 0
def w676427 : Prop := V.w291498 → w340989 → w431526 → w229598
def w211650 : Prop := w139441 fun {M _ _ _} H => ∀ p r k, w812906 H p r → w085426 H 0 k ≠ 0 → ∃ P : Ideal (v921748 (Fin 3 × Fin (M + 1))), v973332 P (r + r) ∧ w142202 P = w878712 H 0 p k ∧
  w524132 P (fun i : Fin (M + 1) × Fin (M + 1) => X (0, i.1) * X (1, i.2)) ∧ ∀ T : Set (Fin (M + 1) → ℂ), (∃ᶠ x in gen p, x ∈ T) → ∃ᶠ x in gen P, w144888 x 0 ∈ T ∧ w144888 x 1 ∈ T
def w767382 : Prop := w261321 → w390190 → w892165 → v508713 → w256031 → w585368 → w437480 → w340989 → w214240 → w229598 → w211650
def w955122 (b : ℕ) : Fin 2 ⊕ Fin b → Fin 3 := Sum.elim Fin.castSucc fun _ => 2
def w596459 : Prop := w139441 fun {M D θ _} H => ∀ p r o k (P : Ideal (v921748 (Fin 3 × Fin (M + 1)))) (δ : ℕ → ℕ) (μ : Measure (Fin 3 × Fin (M + 1) → ℂ)), w812906 H p r → w085426 H o k ≠ 0 → v973332 P (r + r) → w142202 P = w878712 H o p k →
  let u := fun i (z : Fin 3 × Fin (M + 1) → ℂ) => w779923 θ.F D (w144888 z i); (∀ i, Z.w435135 (w142202 P) (u i)) →
  (∀ b, (Z.w317680 (w142202 P) fun (_ : Fin (r + r)) z => ∑ i, u (w955122 b i) z) = δ b • μ) → ∃ c : ℝ, ∀ b : ℕ, δ b ≤ c * (b + 1) ^ r
def w669319 : Prop := w261321 → v508713 → w585368 → w153551 → w544176 → w229598 → w596459
def w383503 : Prop := w139441 fun {M _ θ _} H => w534253 H → ∀ A p r k, w812906 H p r → w085426 H 0 k ≠ 0 → (∀ ε > 0, ∃ᶠ y in gen p, v674267 A (v990159 θ) y < ε) →
  ∃ Q : Ideal (v921748 (Fin (M + 1))), ∃ j ≤ r, v973332 Q j ∧ ∀ x ∈ w878712 H 0 p k, w144888 x 2 ∈ w142202 Q
def w330461 : Prop := w261321 → w896220 → w648548 → w710439 → w329354 → w383877 → w885102 → w678707 → v508713 → w526541 → w110833 → w296230 → w211650 → w596459 → w383503
def w037692 : Prop := w139441 fun {M _ _ _} H => ∀ p r k (Q : Ideal (v921748 (Fin (M + 1)))) j (S : Set (Fin (M + 1) → ℂ)), w812906 H p r → w085426 H 0 k ≠ 0 → j ≤ r → v973332 Q j → (∀ x ∈ w878712 H 0 p k, w144888 x 2 ∈ w142202 Q) → w667230 S → w142202 p ⊆ S →
  ∃ (z₀ : _) (L : Submodule ℂ (V.V H)), finrank ℂ L = r ∧ (∀ v ∈ L, w085426 H (z₀ + v) ∈ S) ∧ ∃ᶠ y in gen p, y ∈ co ((w085426 H <| z₀ + ·) '' L)
def w907796 : Prop := w261321 → V.w291498 → w585368 → w340989 → w431526 → w037692
def w070045 : Prop := w139441 fun {M _ _ _} H => ∀ (S : Set (Fin (M + 1) → ℂ)) z₀ (L : Submodule ℂ (V.V H)), w667230 S → (∀ v ∈ L, w085426 H (z₀ + v) ∈ S) → dim S ≤ finrank ℂ L + 1 → w833697 H L
def w011592 : Prop := w275580 → V.w711017 → V.w291498 → V.w705103 → w340989 → w070045
def w180689 : Prop := w139441 fun {_ _ θ _} H => ∀ A z₀ L, w833697 H L → (∀ ε > 0, ∃ v ∈ L, v674267 A (v990159 θ) (w085426 H (z₀ + v)) < ε) → ∃ v ∈ L, V.w816339 H (z₀ + v)
def w296812 : Prop := v549765 → w678707 → V.w537072 → V.w731612 → w240200 → w726229 → w930970 → w624149 → w296230 → w180689
def w582346 : Prop := w139441 fun {_ _ θ _} H => w534253 H → ∀ A S, S ⊆ w751243 H → w667230 S → w581559 A θ S →
  ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)), V.w816339 H z₀ ∧ w833697 H L ∧ dim S = finrank ℂ L + 1 ∧ S = co ((w085426 H <| z₀ + ·) '' L)
def w742001 : Prop := w678707 → v508713 → w834191 → w214240 → w383503 → w037692 → w070045 → w180689 → w582346

def w517145 : Prop := w741866 fun H _ _ _ _ x e => v904517 (w857491 H 0 x) ⊆ w751243 H ∧ ∀ i, w851393 (Set.range (w857491 H 0 x)) {x i / ∏ j, x (e j) ^ H.χ i j}
def w823098 : Prop := w261321 → w390190 → w256031 → w834191 → w340989 → w214240 → w517145
def w220816 : Prop := w741866 fun {_ _ θ _} H A _ _ _ x _ => ∀ J, w851393 (Set.range (v424999 H J x)) (Set.range x) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ y in gen (w001567 ℂ x), v674267 A (v990159 θ) (v424999 H J y) < δ → v674267 A (v990159 θ) y < ε
def w264045 : Prop := w261321 → w648548 → w892165 → w383877 → w678707 → v508713 → w726229 → w220816
def w110969 : Prop := w741866 fun {M _ _ _} H A _ _ _ x e => ∀ (J : Finset (Fin H.t)) N (k : Type) [Field k] [Algebra ℂ k] (y : Option (Fin N) × Fin (M + 1) → k), w851393 (Set.range (v424999 H J x)) (Set.range x) →
  (∀ i, w001567 ℂ (w144888 y i) = w001567 ℂ x ∧ w857491 H 0 (w144888 y i) = w857491 H 0 (w144888 y none)) →
  AlgebraicIndependent (adjoin ℂ (Set.range (w144888 y none))) (fun i : Fin N × J => y (some i.1, e i.2) / y (none, e i.2)) →
    ∀ ε > 0, ∃ᶠ z in gen (w001567 ℂ y), ∀ i j, A.h ![z (some i, e j), z (none, e j)] < ε
def w490720 : Prop := w261321 → w390190 → w370465 → w021657 → w678707 → v508713 → w340989 → w726229 → w220816 → w110969
def w561510 : Prop := w741866 fun H _ _ _ _ x e => ∀ J : Finset (Fin H.t), let a := Set.range (w857491 H 0 x); adjoin ℂ (Set.range x) = ⊤ → AlgebraicIndependent (adjoin ℂ a) (fun j : J => x (e j)) →
  w851393 (a ∪ (x ∘ e) '' J) (Set.range x) → ∀ k ∉ J, ∃ n : Fin H.t → ℤ, n k ≠ 0 ∧ (∀ j ∉ J, j ≠ k → n j = 0) ∧ w851393 a {∏ j, x (e j) ^ n j}
def w411499 : Prop := v508713 → w527820 → w851219 → w693970 → w110969 → w561510
def w830991 : Prop := w139441 fun {_ _ θ B} H => ∀ τ : v298013, ∃ c : ℝ, ∀ x ∈ (τ ∘ ·) '' B, ∀ j, let y := fun l : ℕ => (ev (w731930 τ θ.F))^[l] x
  (∀ l, w857491 H 0 (y l) ≠ 0 ∧ w857491 H (Pi.single j 1) (y l) ≠ 0) → (∀ᶠ l : ℕ in atTop, |w553964 H j (y l)| ≤ l ^ 2) → |w553964 H j x| ≤ c
def w455045 : Prop := w261321 → w896220 → w122920 → V.w731612 → w437480 → w834191 → w340989 → w068340 → w830991
def w322658 : Prop := w741866 fun {_ _ θ _} H A _ _ _ x _ => ∀ μ, w085283 A (w001567 ℂ x) (v873229 A θ (w001567 ℂ x) X) μ → ∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ,
  w857491 H 0 z ≠ 0 ∧ ∀ j, w857491 H (Pi.single j 1) z ≠ 0 ∧ |w553964 H j z| ≤ c
def w643233 : Prop := w261321 → w896220 → w370465 → v549765 → w678707 → v508713 → V.w731612 → w565434 → w340989 → w830991 → w322658
def w675701 : Prop := w741866 fun {M _ θ _} H A _ _ _ x _ => w534253 H → ∀ (κ : Type) [Fintype κ] (α β : κ → v921748 (Fin (M + 1))) k μ, aeval x (β k) ≠ 0 →
  w851393 (Set.range (w857491 H 0 x)) (Set.range fun i => aeval x (Sum.elim α β i) / aeval x (β k)) → w085283 A (w001567 ℂ x) (v873229 A θ (w001567 ℂ x) X) μ →
  (∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ, ‖ev (w731930 τ α) z‖ ≤ c * ‖ev (w731930 τ β) z‖) → w927200 (w001567 ℂ x) α β
def w158587 : Prop := w261321 → w390190 → w648548 → w892165 → w121271 → w678707 → v508713 → w437480 → w834191 → w340989 → w726229 → w526541 → w455358 → w517145 → w675701
def w219913 : Prop := w741866 fun H _ _ _ _ x e => w534253 H → ∀ n : Fin H.t → ℤ, w851393 (Set.range (w857491 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ c : ℝ, ∀ y ∈ w142202 (w001567 ℂ x), (∀ j, y (e j) ≠ 0) → ∑ j, n j * w553964 H j y ≤ c
def w592878 : Prop := w261321 → w648548 → w892165 → w678707 → v508713 → w526541 → w517145 → w322658 → w675701 → w219913
def w283504 : Prop := w741866 fun H _ _ _ _ x e => w534253 H → ∀ z₀ (L : Submodule ℂ (V.V H)) (n : Fin H.t → ℤ), (∀ v ∈ L, w085426 H (z₀ + v) ∈ v904517 (w857491 H 0 x)) → w851393 (Set.range (w857491 H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ (h : V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ᶠ y in gen (w001567 ℂ x), ∀ v ∈ L, ∀ (u : V.U H) (c : ℂ), y = c • H.Φ (z₀ + v, u) → exp (∑ j, n j * u j - h v) ∈ G
def w315837 : Prop := w261321 → w390190 → V.w374916 → w815444 → w459012 → w834191 → w340989 → w068340 → w219913 → w283504
def w447711 : Prop := w139441 fun {M _ _ _} H => ∀ z₀ L (T : Set (Fin (M + 1) → ℂ)) (R : Set (V.V H × V.U H)), w833697 H L → IsClosed R → (∀ y ∈ T, (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
  ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → (v, u) ∈ R) → ∀ p, H.Φ p ∈ closure T → ∃ v ∈ L, ∃ u, ∃ c : ℂ, H.Φ p = c • H.Φ (z₀ + v, u) ∧ (v, u) ∈ R
def w875239 : Prop := V.w731612 → w340989 → w447711
def w565843 : Prop := w741866 fun H _ _ _ _ x e => ∀ z₀ (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)), v904517 (w857491 H 0 x) = co ((w085426 H <| z₀ + ·) '' L) →
  AlgebraicIndependent (adjoin ℂ (Set.range (w857491 H 0 x))) (fun j : J => x (e j)) → ∀ T ∈ gen (w001567 ℂ x), ∃ O : Set (V.V H × V.U H), IsOpen O ∧ (∃ p ∈ O, p.1 ∈ L) ∧
    ∀ p ∈ O, p.1 ∈ L → ∃ (u : V.U H) (c : ℂ), (∀ j ∈ J, u j = p.2 j) ∧ c • H.Φ (z₀ + p.1, u) ∈ T
def w284462 : Prop := w261321 → w390190 → V.w731612 → w834191 → w340989 → w565843
def w804198 : Prop := w741866 fun {_ _ θ _} H _ _ _ _ x _ => ∀ J z₀ (u₀ u₁ : V.U H) (L : Submodule ℂ (V.V H × V.U H)), w851393 (Set.range (v424999 H J x)) (Set.range x) → H.Φ (z₀, u₁) ∈ θ.w946676 → (∀ j ∈ J, u₀ j = u₁ j) →
  (∀ v ∈ L, H.Φ ((z₀, u₀) + v) ∈ v904517 x) → w486858 {y | ∃ v ∈ L, ∃ c : ℂ, y = c • H.Φ ((z₀, u₀) + v)} (v904517 x) → dim (v904517 x) = finrank ℂ L + 1 → H.Φ (z₀, u₀) ∈ θ.w946676
def w880199 : Prop := w261321 → w370465 → v549765 → w825489 → w678707 → V.w731612 → w834191 → w726229 → w220816 → w804198
def w737949 : Prop := w741866 fun H _ _ _ _ x e => w534253 H → adjoin ℂ (Set.range x) = ⊤ → ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)) (n : Fin H.t → Fin H.t → ℤ) (h : Fin H.t → V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), V.w816339 H z₀ ∧ w833697 H L ∧
  v904517 (w857491 H 0 x) = co ((w085426 H <| z₀ + ·) '' L) ∧ AlgebraicIndependent (adjoin ℂ (Set.range (w857491 H 0 x))) (fun j : J => x (e j)) ∧ w851393 (Set.range (v424999 H J x)) (Set.range x) ∧
  dim (v904517 x) = finrank ℂ L + J.card + 1 ∧ G.Finite ∧ (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) ∧ ∀ᶠ y in gen (w001567 ℂ x), (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
    ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → ∀ k ∉ J, exp (∑ j, n k j * u j - h k v) ∈ G
def w146626 : Prop := w261321 → w390190 → w678707 → v508713 → w834191 → w340989 → w726229 → w582346 → w517145 → w561510 → w283504 → w737949
def w050771 : Prop := w139441 fun {_ _ θ B} H => w534253 H → ∀ A S, w667230 S → S ⊆ B → (∃ p, H.Φ p ∈ S) → w581559 A θ S → H.v502029 S ∧
  ∃ 𝒜 : Set (AffineSubspace ℂ (V.V H × V.U H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def w787766 : Prop := w261321 → w122920 → w771037 → w384224 → V.w711017 → V.w291498 → V.w731612 → w678707 → v508713 → w637769 → w834191 → w340989 → w447711 → w565843 → w804198 → w737949 → w050771
end w957154.T
