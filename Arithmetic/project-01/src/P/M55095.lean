import P.M26055
import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def w231031 (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def w373349 (f : w247009 K de) (x : Option K) : Option K := w231031 (f.v089970 (w752720 x))

def w255389 (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def w573381 (f : w247009 K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.v089970^[n] v) / (de : ℝ) ^ n

def v115716 (f : w247009 K de) : ℝ := finrank ℚ K + w458449 de ![f.F, f.G]

theorem w484841 (f : w247009 K de) (x : Option K) : w633609 f x = w573381 f (w752720 x) := rfl

end Defs

def v132643 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : w247009 K de),
  (w255389 f.F).natDegree ≤ de ∧ (w255389 f.G).natDegree ≤ de ∧ IsCoprime (w255389 f.F) (w255389 f.G) ∧
  ((w255389 f.F).coeff de ≠ 0 ∨ (w255389 f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), w029893 de ![f.F, f.G] (0, k) = (w255389 f.F).coeff k ∧
    w029893 de ![f.F, f.G] (1, k) = (w255389 f.G).coeff k) ∧
  (∀ v i, f.v089970 v i = ∑ k : Fin (de + 1), w029893 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.v089970 ![x, 1] = ![(w255389 f.F).eval x, (w255389 f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.v089970 v ≠ 0) ∧ ∀ (c : K) v, f.v089970 (c • v) = c ^ de • f.v089970 v

def w064955 : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def v773960 : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.v089970 v) - de * logHeight v| ≤ C * v115716 f

def w654583 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (w573381 f v)) ∧
    0 ≤ w573381 f v ∧ |w573381 f v - logHeight v| ≤ C * v115716 f ∧ w573381 f (f.v089970 v) = de * w573381 f v ∧
    (∀ c : K, c ≠ 0 → w573381 f (c • v) = w573381 f v) ∧ w573381 f (w752720 (w231031 v)) = w573381 f v

def w882884 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (u : GL (Fin 2) K),
  ∃ g : w247009 K de, v115716 g = finrank ℚ K + w458449 de (w623709 u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.v089970 (u.1.mulVec v) = u.1.mulVec (f.v089970 v) ∧ (v ≠ 0 → w573381 g (u.1.mulVec v) = w573381 f v)

def w030224 : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : w247009 K de),
  ∃ g : w247009 K (de ^ n), ∀ v, g.v089970 v = f.v089970^[n] v

def w323815 : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : w247009 L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.v089970 ![x, 1]) ≤ 2 * U) → w775258 U n A

def w076961 {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : w247009 K de) (g : w247009 L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def w456561 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : w247009 K de), ∃ g : w247009 L de, w076961 s f g

def w849695 : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : w247009 K de) (g : w247009 L de), w076961 s f g →
    finrank ℚ K * v115716 g = finrank ℚ L * v115716 f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * w573381 g (fun i => s (v i)) = finrank ℚ L * w573381 f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.v089970^[n] (fun i => s (v i)) = c • fun i => s (f.v089970^[n] v i)

def w332475 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (U : ℝ),
  C * v115716 f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → w775258 (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * w573381 f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : w478944) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.v089970^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * w573381 f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : v886155 L P (U * finrank ℚ L),
      A.w077896 s X fun x => f.v089970^[J] ![x, 1] 0 / f.v089970^[J] ![x, 1] 1

def w561542 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ w332475 de C

def w839687 : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : w247009 K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', w373349 g (x.map s) = y.map s) → ∃ f : w247009 K' de, w076961 s f g

def w471836 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : w247009 K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, w373349 f x = y) → T.card ≤ de

def w459039 : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, w231031 (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def w367924 : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : w478944, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def w081408 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → w332475 de C → w524132 de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → v115716 f ≤ 2 * size f → (∀ x ∈ T, w633609 f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* w340002, σ ≠ σ' → ¬ w739545 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def w155643 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → w332475 de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* w340002),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → v115716 f ≤ 2 * size f → (∀ x ∈ T, w633609 f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → w739545 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : w247009 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, w633609 f x ≤ η * size f) → ∀ x ∈ T', w633609 f' x ≤ η * size f'

def w967217 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : w247009 K de) (T' : Finset (Option K)), size g = size f ∧ v115716 g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, w633609 g x' = w633609 f x

structure w238049 : Prop where
  m0 : v132643
  m1 : w064955
  w066881 : w790561 → v132643 → v773960
  w894543 : v132643 → v773960 → w654583
  w258653 : v132643 → w654583 → w882884
  w743280 : w030224
  w399601 : v132643 → w323815
  w617312 : w456561
  w708603 : v132643 → w064955 → w654583 → w849695
  w844132 : v132643 → w654583 → w030224 → w323815 → w456561 → w849695 → w561542
  w475316 : v132643 → w839687
  w745251 : v132643 → w471836
  f1 : w459039
  f2 : w367924
  w270089 : w921354 → w672972 → w967217 → w081408
  w896826 : v870906 → v132643 → w654583 → w882884 → w030224 → w849695 → w839687 → w471836 → w459039 → w367924 → w967217 → w155643
  w493812 : w654583 → w882884 → w967217
  w207706 : w561542 → w081408 → w155643 → w967217 → ∀ de, w576900 de

theorem w256891 (h : w955829) (t : w238049) (de : ℕ) : w576900 de := by
  obtain ⟨w849435, w407511, key⟩ := h.w421671
  have w894543 := t.w894543 t.m0 (t.w066881 h.w905775 t.m0)
  have w258653 := t.w258653 t.m0 w894543
  have w605206 := t.w708603 t.m0 t.m1 w894543
  have c := t.w493812 w894543 w258653
  exact t.w207706 (t.w844132 t.m0 w894543 t.w743280 (t.w399601 t.m0) t.w617312 w605206) (t.w270089 w849435 w407511 c)
    (t.w896826 key t.m0 w894543 w258653 t.w743280 w605206 (t.w475316 t.m0) (t.w745251 t.m0) t.f1 t.f2 c) c de

end w018216.v568754
