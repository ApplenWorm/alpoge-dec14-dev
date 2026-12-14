import P.M19671
import P.M39647
import P.M36587
import P.M86236

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField Set GT Module
open w803620 (w046856 w558999 w159674 w558847 w387038 v021549 w588642 w161820 w220459 w369767 w746031 w392597 v080436 v775441 ht w296947)
open w341306.w618655 (w686899)
open w955610 (w001567 Over)
open w740347.w196953.J (w707046)
open Fintype (card)
open w848704 (w687479)
open w419881.w688233
section w395860
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def w253276 (ξ : ι → K) : Prop := ∀ q : ι → k, w001567 k ξ ≤ w001567 k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ w001567 k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def w943200 (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ w253276 k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def w733712 (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ w001567 k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def w351783 (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', w387038 (k := k) y D' ∧ ∀ a, w746031 (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def w626960 (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ w161820 D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (w392597 D (l * b)) ≤ (s * b) ^ card σ
def w403459 (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, w161820 D m (fun O => ht x O ^ c) g
def w915440 (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ w392597 D (l * j), w588642 D O (l * j) t (O.valuation π ^ j)
end w395860
def w944105 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  w558847 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → w943200 k σ x → v667774 k s x → w626960 D s l x u → w403459 D s x → p k K σ D M x l
def w189009 (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  w558847 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def w448447 : Prop := w189009 fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → w253276 k σ ξ
def w412175 : Prop := w189009 fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → w253276 k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), w733712 k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def w211356 : Prop := w189009 fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, w733712 k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  w220459 k O u i → (∀ j ≠ i, u j ∈ range ξ) → w351783 k O (ξ ∘ J)
def w365185 : Prop := w189009 fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), w220459 k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def w786402 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → w351783 k O y → w707046 D y ≠ 0 ∧ (∀ m g γ, w588642 D O m g γ ↔ O.valuation g ≤ γ * O.valuation (w707046 D y) ^ m) ∧
  ∀ π, w369767 O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def w334258 : Prop := w189009 fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → w943200 k σ x → (∀ O b, w544874 k x σ O b → ∃ J : σ → ι, w351783 k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, w544874 k x σ O b → w588642 D O m g 1) → g ∈ w392597 D m
def w452652 (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def w229264 : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, w452652 b P
def w828453 : Prop := ∀ (Γ : w632472) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), w417231 Γ b → w417231 Γ n → w309431 Γ P → w418122 Γ fun a => Irreducible (P a) → w452652 (b a) (P a)
def w106687 : Prop := w686899 fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, w452652 b P
def w843058 : Prop := w229264 → w828453 → w106687
def w478702 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, w001567 ℂ z = Ideal.span {P} → w452652 b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); w943200 ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def w008321 : Prop := w686899 fun s a => w558847 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), w626960 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ w392597 D (l * j), ∀ t' ∈ w392597 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def w630782 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := w707046 D fun a => x (J a) / x b
  1 ∈ range x → w544874 k x σ O b → (w351783 k O fun a => x (J a) / x b) → w369767 O π → w161820 D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', w161820 D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def w009565 : Prop := w686899 fun s e => w944105 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, w544874 k x σ O b → (w351783 k O fun a => x (J a) / x b) → w369767 O π → w915440 D (l * (2 * s + 1)) O π ∨
  ∃ g, w161820 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (w707046 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def w303248 : Prop := w686899 fun s B => w944105 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, w803620.v657442 k U = w296947 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ w803620.v657442 k x ^ B
def w719271 : Prop := ∀ s, w944105 s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, w544874 k x σ O b → w369767 O π → w915440 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def w811879 : Prop := w686899 fun s B => w944105 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def w170018 : Prop := w442759 → w009565 → w303248 → w719271 → w811879

def w357067 (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], v775441 k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → w387038 (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → w626960 D s l z u → (v → w403459 D (n + 1) z) → l ≤ B
def w038654 : Prop := w686899 fun s B => w357067 s B True ℂ
def w543337 : Prop := w686899 fun s B => ∀ (k : Type) [Field k] [Algebra w687479 k], v021549 w687479 k → w357067 s B False k
def w605234 : Prop := w106687 → w478702 → w811879 → w038654
def w190694 : Prop := w558847 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra w687479 k], v021549 w687479 k → ∀ l > 0, w392597 D l ≠ ⊥ → w403459 D (card σ + 1) z
def w220427 : Prop := w190694 → w038654 → w543337
def w954675 (n m : ℕ) : Prop := w046856 fun k K _ _ _ => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k K → Algebra.trdeg k K = n → w909576 k K → v080436 k K m
def w835588 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, w954675 d m) → w558847 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k K → w909576 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (w392597 D w) → ∃ l > 0, l ≤ C n m * μ ∧ v080436 k K l
def w883580 : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, w954675 d m) → 0 < f n m ∧ w954675 n (f n m)
def w049642 : Prop := w835588 → w543337 → w883580
def w681056 : Prop := w686899 fun n m => 0 < m ∧ w046856 fun k K _ _ _ => v775441 k K → Algebra.trdeg k K ≤ n → w909576 k K → v080436 k K m
def w784154 : Prop := w883580 → w681056
def w546555 : Prop := w681056 → w978068 → v006515 → v893965.v868193
def w566471 : Prop := w681056 → v406858 → v083320 → v028199 → v893965.v819083
def w794137 : Prop := w681056 → w772194 → v125222 → w626514 → v893965.w075803
theorem v538031 (tb : w442759) (w868153 : w009565) (emb : w303248) (fix : w719271) (co : w170018) (rc : w229264) (w510753 : w828453) (w398963 : w843058) (w057762 : w478702) (lc : w605234) (w733006 : w190694) (lq : w220427) (cl : w835588) (st : w049642)
    (le : w784154) : w681056 := le (st cl (lq w733006 (lc (w398963 rc w510753) w057762 (co tb w868153 emb fix))))
end w258468
