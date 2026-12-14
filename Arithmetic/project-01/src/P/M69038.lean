import P.M32657

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
open w848704 (w687479)
section w395860
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def v778588 (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def v657442 (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def w850611 (D : κ → R → R) (x : ι → R) : Submodule Ω R := v657442 Ω fun J : Option κ → ι => v778588 D (x ∘ J)
variable (Ω) in
structure w558391 (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * v657442 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ w850611 Ω D x ^ e * v657442 Ω x ^ N
variable (Ω) in
def w467740 (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * w850611 Ω D x ^ w * v657442 Ω x ^ (a - w * (Fintype.card κ + 1))
def v887503 (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def w767388 [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, w387038 (k := k) (Z t y ι) D → w161820 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def w059037 : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => w059037 ψ (j ∘ π) / w059037 ψ j)
variable (Ω) in
def w450223 : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end w395860
def w671555 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, v021549 k Ω → IsTranscendenceBasis k t → w387038 y D → v775441 Ω R → w909576 Ω R → p Ω R τ κ t y D
def w225957 (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, v499093 ι → p L ι
def w133799 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def w811516 : Prop := w558847 fun Ω R _ _ _ _ _ _ y D => w909576 Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), w558391 Ω y (D ·) x θ e N
def w870198 : Prop := w558847 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, w558391 Ω y (D ·) x θ e N → w909576 Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ w467740 Ω (D ·) x θ a w, w161820 D (e * a + w) (fun _ => 1) g
def w141199 : Prop := w811516 → w870198 → w846000 → w710439 → w164138 → w969590 → w825979
def w230445 : Prop := w133799 fun k _ => w671555 k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, w558391 Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ w467740 Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), v657442 Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, w225957 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, w767388 k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def w383877 : Prop := w558847 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  w161820 D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * v657442 Ω μ
def w108477 : Prop := w558847 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, w558391 Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ v887503 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ w467740 Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ v657442 Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def w859282 : Prop := w558847 fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), v778588 (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ v657442 Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ v657442 Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def w459012 : Prop := w671555 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), w450223 Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), w225957 w687479 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => w767388 w687479 t y ι m c b (g • w059037 ψ ι)
def v959244 (k : Type) [Field k] : Prop := w671555 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, w161820 D m (fun _ => 1) (ψ i)) ∧
  ∀ n, w225957 k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, w767388 k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def w976268 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra w687479 Ω] [Algebra Ω L] [Algebra w687479 L] [IsScalarTower w687479 Ω L] [Algebra w687479 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), v021549 w687479 L →
  IsTranscendenceBasis w687479 t → w220459 w687479 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : w687479, ∃ h, φ ⟨algebraMap w687479 L c, h⟩ = algebraMap w687479 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  w909576 (adjoin w687479 (range s)) S → w909576 Ω L

def w938007 : Prop := w558847 fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', w220459 k O z i → w369767 O π → w387038 (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (w707046 D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → w387038 (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def w937896 : Prop := v959244 w687479 → ∀ (F : Type) [Field F] [Algebra w687479 F], v021549 w687479 F → v959244 F
def w534052 : Prop := w133799 fun k _ => w671555 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, w220459 k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, w225957 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | w220459 k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (w369767 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, w387038 (k := k) (Z t y ι) D → ∀ a, w746031 (D a) O' univ)
def w066221 : Prop := w133799 fun k _ => v959244 k → w671555 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => w909576 k Ω → w909576 k R
def w322361 : Prop := w846000 → w456900 → w825979 → (∀ (F : Type) [Field F] [Algebra w687479 F], v021549 w687479 F → v959244 F) → w066221 → w444992
def w189009 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  w988133 fun k Ω R _ _ _ _ _ _ => v021549 Ω R → v775441 Ω R → ∀ r ψ, w450223 Ω ψ → p k Ω R r ψ
def w224932 : Prop := w189009 fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], w225957 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => w059037 ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def w781405 : Prop := w189009 fun k Ω R _ _ _ _ _ r ψ => w909576 Ω R → ∃ s₀, ∀ s ≥ s₀, w225957 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def w873850 : Prop := w671555 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, w225957 w687479 Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField w687479 L, w909576 w687479 W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def w793860 : Prop := w846000 → w931621 → w243048 → w896348 → w164138 → w969590 → w224932 → w781405 → w459012 → w873850
def w553124 : Prop := w846000 → w456900 → w825979 → w357598 → w896348 → w720146 → w994896 → w873850 → w664009
def w974484 : Prop := w866873 → w456900 → w825979 → w976268 → v850837

def w384032 : Prop := ∀ (W : Type) [Field W] [CharZero W], w909576 ℚ W → w703009 ℚ W → Algebra.IsAlgebraic ℚ W
def w392738 : Prop := w046856 fun Ω R _ _ _ => ∀ [CharZero Ω], w703009 ℚ Ω → w703009 Ω R → v775441 Ω R ∧ ∀ C : IntermediateField Ω R, w909576 Ω C → C = ⊥
def w328428 : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra w687479 L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ w001567 w687479 c,
  ∀ (c' : ι → w687479) (L' : Type) [Field L'] [Algebra w687479 L'] (w005195 : ν → L'), s ∉ w001567 w687479 c' → w001567 w687479 (Sum.elim c ξ) ≤ w001567 w687479 (Sum.elim (algebraMap _ L' ∘ c') w005195) →
    (∀ x : ν → w687479, w001567 w687479 (Sum.elim c ξ) ≤ w001567 w687479 (Sum.elim c' x) → w001567 w687479 w005195 ≤ w001567 w687479 x) → w909576 w687479 (adjoin w687479 (range (w005195 ∘ e))) →
    w909576 (adjoin w687479 (range c)) (adjoin (adjoin w687479 (range c)) (range (ξ ∘ e)))
def w264092 : Prop := w456900 → w994896 → w392738 → w328428 → v419420
def w212039 : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → w687479), v468098 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ v468098 B Z
def w696546 : Prop := w212039 → v419420 → v748001
def w008321 : Prop := v748001 → v028199
def w001650 : Prop := GT.v173904 → w456900 → v028199 → w836867
end w803620
