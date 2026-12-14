import P.M69038

set_option autoImplicit false
noncomputable section
namespace w232442
open IntermediateField GT w955610 w740347.w196953.J Submodule Set w803620 Classical Pointwise
open w848704 (w687479)
section w395860
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def w534867 (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def w951490 (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure w009260 (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * v657442 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ w850611 Ω D x ^ e * U * v657442 Ω x ^ N
def w269095 (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ w534867 T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, w161820 D e (w951490 · T) (θ * a)
def w335949 [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, w927134 k O → (∀ β, w O < O.valuation β ^ s → w588642 D O 1 g (O.valuation β)) ∧ (q O → w588642 D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def w486039 (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, w387038 (k := k) (Z t y j) D → w161820 D m (fun O => w951490 O (b.image (algebraMap Ω L)) * ∏ i, w951490 O (T.image (j i))) g
variable (k) in
def w309457 (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, w387038 (k := k) (Z t y j) D →
  w335949 D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, w951490 O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, w951490 O (b.image (j i)) ≤ w951490 O (a.image (j i))) g
variable (Ω) in
structure w654877 (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  w641148 : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ w951490 O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → w951490 O b ≤ w951490 O a → w951490 O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, w335949 D s (w951490 · w) (fun O => w951490 O b ≤ w951490 O a) g → g ∈ V
end w395860
def w817750 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, v021549 k Ω → IsTranscendenceBasis k t → w387038 y D → v775441 Ω R → p Ω R τ κ t y D

def w326634 : Prop := w558847 fun k _ _ _ _ _ _ _ _ D => ∀ m w g, w534867 w → w161820 D m (w951490 · w) g → ∀ O, Over k O → w588642 D O m g (w951490 O w)
def w830746 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, w387038 (k := Ω) y D → ∀ m w (G : Finset R), w534867 w → (∀ g ∈ G, w161820 D m (w951490 · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, w588642 D O m g (w951490 O (b.image (algebraMap Ω R)) * w951490 O w)
def w956105 : Prop := w133799 fun k _ => w817750 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 k Ω R I fun L _ _ _ _ j =>
  ∀ D', w387038 (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, w588642 D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    w588642 D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def w424432 : Prop := w170348 fun k F _ K _ _ _ _ _ _ _ _ j => v775441 k K → v810589 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', w387038 (k := k) z D → w387038 (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, w161820 D' m (w951490 · (T.image j)) (j g) ↔ w161820 D m (w951490 · T) g) ∧ ∀ g, w161820 D' m (w951490 · (T.image j)) g → g ∈ span F (j '' {g | w161820 D m (w951490 · T) g})
def w232284 : Prop := w133799 fun k _ => w817750 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, w486039 k t y j m b T g → g ∈ ∏ i, (span Ω {g | w161820 D m (w951490 · T) g}).map (j i).toLinearMap
def w588841 : Prop := w558847 fun Ω R _ _ _ _ _ _ y D => ∀ T e, w269095 D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), w009260 Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def w709148 : Prop := w558847 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), w009260 Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  w467740 Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ w467740 Ω (D ·) x θ a 1, w161820 D (e * a + 1) (w951490 · (T ^ a)) g
def w559587 : Prop := w817750 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, w269095 D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, w486039 w687479 t y j (e * A + 1) b (T ^ A) g
def w852311 : Prop := w558847 fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, w654877 Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def w842233 : Prop := w558847 fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), v887503 (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def w722414 : Prop := w817750 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, w654877 Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ v657442 Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), w225957 w687479 Ω R (Λ × Fin r) fun _ _ _ _ _ j => w309457 w687479 t y j s b₀ w a b (g • w059037 ψ j)
def w338309 : Prop := w133799 fun k _ => w817750 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), w534867 w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → w951490 O b ≤ w951490 O a → w951490 O a' ≤ w951490 O w * w951490 O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 k Ω R I fun _ _ _ _ _ j =>
    ∀ g, w309457 k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → w486039 k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def w602770 : Prop := w133799 fun k _ => w817750 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), w534867 T → w534867 a → a ⊆ b →
  (∀ g, w161820 D m (w951490 · T) g → ∀ c ∈ b, w161820 D m (w951490 · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 k Ω R I fun _ _ _ _ _ j => ∀ g, w486039 k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → w486039 k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end w232442
