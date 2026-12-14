import P.M32806

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter Module
open Fintype (card)
open w848704 (w687479)
section w395860
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure w151962 (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def w553964 (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * w707046 D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra w687479 S] (s : β → S) (Δ : β ⊕ σ → Derivation w687479 S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → v778588 (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) w687479) g n r w c, w707046 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * w707046 Δ v ∈ Ψ (r * w + 1) (r * c) → g * w707046 Δ v ∈ Ψ (w + 1) c
def v163401 {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end w395860
def w139441 (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra w687479 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation w687479 S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra w687479 Ω] [Algebra Ω L] [Algebra w687479 L] [IsScalarTower w687479 Ω L] [Algebra w687479 S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, v021549 w687479 L → IsTranscendenceBasis w687479 t → w387038 (k := Ω) y D →
    w220459 w687479 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → w369767 O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : w687479, ∃ h, φ ⟨algebraMap w687479 L c, h⟩ = algebraMap w687479 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    w387038 (k := w687479) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def w600981 : Prop := w139441 fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ v163401 φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = v163401 φ {g | w161820 D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def w497402 (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra w687479 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation w687479 S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra w687479 F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra w687479 S] [IsScalarTower F K S] [IsScalarTower w687479 F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis w687479 s → w387038 (k := F) y D →
    w387038 (k := w687479) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def w345090 {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def w852138 : Prop := w497402 fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → w151962 (l := l) x a X e h δ → w707046 D h ≠ 0 → 0 < W → w345090 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ v657442 F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ v657442 F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * w553964 D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def w831040 : Prop := w558847 fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), w151962 (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ w707046 D h ≠ 0 ∧ w707046 D u / w553964 D e h ∈ O
def w013798 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, w151962 x a (X i) (e i) (h i) (δ i) ∧
    w707046 D (h i) ≠ 0 ∧ ∀ j, X i * g j / w553964 D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, v657442 F x ^ (c + N) ≤ v657442 F (X ^ c) * v657442 F x ^ N
def w390360 : Prop := w558847 fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ w392597 D m) → ∃ (M : ℕ) (x : Fin M → K), w013798 y D x a m g
def w249459 : Prop := w497402 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  w013798 y D x a m g → 0 < W → w345090 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ v657442 F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def w619517 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra w687479 k] [Algebra w687479 F], Prop) : Prop :=
  w988133 fun k F K _ _ _ _ _ _ => ∀ [Algebra w687479 k] [Algebra w687479 F] [IsScalarTower w687479 k F], v021549 w687479 k → v021549 k K → v775441 k K → p k F K
def w148903 : Prop := w619517 fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis w687479 s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra w687479 Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra w687479 L) (_ : Algebra k L) (_ : IsScalarTower w687479 Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra w687479 S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower w687479 F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (w005195 : σ → S) (j : K →ₐ[k] L) (a : K),
    v810589 Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ v021549 w687479 L ∧ IsTranscendenceBasis w687479 t ∧
    w220459 w687479 O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ w369767 O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : w687479, ∃ h, φ ⟨algebraMap w687479 L c, h⟩ = algebraMap w687479 S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = w005195 i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = v163401 φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K w005195 ∧
    (∀ V : Set K, v163401 φ (span Ω (j '' V)) ⊆ span (adjoin F (range w005195)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, w005195 i ^ γ i ∈ v163401 φ (span Ω (j '' U))
def w111595 : Prop := w619517 fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, w387038 (k := k) z D → 0 < W → Box k F (w392597 D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → v080436 k K (lam + 1)) ∧ (w909576 k K → ∀ m > 0, ∀ d : ℕ, v080436 F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ v857391 F (w392597 D ((lam + 1) * m * W * J + w) : Set K))
def w041965 : Prop := w846000 → w866873 → w456900 → w710439 → w230998 → w992987 → w942037 → w600981 → w852138 → w390360 → w249459 → w148903 → w111595
def w157879 : Prop := w558847 fun k K σ _ _ _ _ _ z D => ∀ [Algebra w687479 k], v021549 w687479 k → ∀ m, ∀ g ≠ 0, w161820 D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (w392597 D ((card σ + 1) * m + 1) : Set K) = ⊤
def w089537 : Prop := ∀ n e : ℕ, ∃ m > 0, w046856 fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → v775441 k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → w909576 k K → v080436 k K m
def w612232 : Prop := ∀ n : ℕ, ∃ m > 0, w046856 fun k K _ _ _ => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k K → Algebra.trdeg k K = n → w909576 k K → v080436 k K m
def w928244 : Prop := w846000 → w456900 → w826593 → w230998 → w942037 → w111595 → w157879 → w089537 → w612232
def w653683 : Prop := w846000 → w456900 → w825979 → w357598 → w230998 → w992987 → w942037 → w111595 → w157879 → w612232 → v893965.v992012
def w969794 : Prop := w558999 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), v893965.v468098 δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ v657442 k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def w670219 : Prop := ∀ N B m : ℕ, ∃ c, w558847 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ v657442 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, w161820 D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def w675701 : Prop := w558999 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), v893965.v468098 δ X → ∀ e, v893965.w685947 e X → v893965.w685947 B X
def w158587 : Prop := w846000 → w942037 → w969794 → w670219 → v893965.v992012 → w675701
def w838790 : Prop := w675701 → v893965.v748001 → v893965.w805659
theorem w033987 (w676138 : w846000) (w102785 : w866873) (sub : w456900) (w641148 : w710439) (w807418 : w825979) (w401430 : w357598) (w786356 : w785269) (w972652 : w771207) (w938558 : w920300) (ord : w453838) (w938749 : w250492) (w266859 : w823793) (w206821 : w171515) (box : w204995)
    (w075181 : w230998) (w790521 : w992987) (w761743 : w942037) (psi : w600981) (w059068 : w852138) (w912079 : w390360) (w156433 : w249459) (w363700 : w148903) (tow : w041965) (w448229 : w157879) (w441847 : w089537) (hm0 : w928244) (w062960 : w653683) (deg : w969794)
    (w464340 : w670219) (w375114 : w158587) (w786445 : w838790) : v893965.v992012 ∧ (v893965.v748001 → v893965.w805659) :=
  have t := tow w676138 w102785 sub w641148 w075181 w790521 w761743 psi w059068 w912079 w156433 w363700
  have b := w062960 w676138 sub w807418 w401430 w075181 w790521 w761743 t w448229 (hm0 w676138 sub (box w676138 w786356 w972652 w938558 ord w938749 w266859 w206821) w075181 w761743 t w448229 w441847)
  ⟨b, w786445 (w375114 w676138 w761743 deg w464340 b)⟩
end w803620
