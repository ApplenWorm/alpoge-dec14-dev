import P.M28939
import P.M03217

set_option autoImplicit false
noncomputable section
namespace w056784.C
open w810138 Matrix Complex Filter Topology
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
open w299695 (E w731930 w524132 w583508 v921748 w548221 w476770 w929030 Ext w818587 w580876)
open w299695.P (w217210 w043594 w942729 w268332 w385834 w744651 w469781 v674267 w353116 w314287 w337609 w435135)
open w228282 (w982834 v918804 w476996 w247873)
open w920401 (w523590 w943200 w451596)
variable {g r : ℕ}

def w537918 (τ : w300491 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def w544947 (i : Option (Fin g)) (u : w217210 g) : ℂ := i.elim 1 u
abbrev w463224 (g M : ℕ) := w529675 g M × Option (Fin g) × Option (Fin g)
def w097175 (M : ℕ) (a : w463224 g M) (p : w541248 g × w217210 g) : ℂ :=
  w268332 M a.1 (fun u => w544947 a.2.1 u * w544947 a.2.2 u * w337609 p.2 u) p.1 / w744651 M p.1
def w924294 (M : ℕ) : w314287 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → w541248 g → ℂ :=
  Sum.elim (w353116 M) (Sum.elim (fun p v => w469781 M v p.1 p.2) fun p v => v674267 M v p.1 p.2)
def w504786 (g M : ℕ) : Set (w541248 g × w217210 g) := {p | p.1 ∈ w583508 g ∧ w385834 M 0 0 (w337609 p.2) p.1 ≠ 0}
def w071842 (M : ℕ) {ν : Type} (φ : ν → w541248 g × w217210 g → ℂ) (b : ℕ) (f : w541248 g × w217210 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ w504786 g M, f p = MvPolynomial.eval (fun a => φ a p) P
def w066881 (M : ℕ) : w463224 g M ⊕ w463224 g M → w541248 g × w217210 g → ℂ := Sum.elim (fun a p => w097175 M a (p.1, 0)) (w097175 M)
def w384715 (τ : w541248 g) (z : w217210 g) (w : ℂ) : w541248 (g + 1) := w074208 (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def w176816 (I : Type) [Fintype I] : List (w523590 I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def v481252 (o : Option (w612121 r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def w821038 (T : w300491 (g + r)) : w300491 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def w720778 (T : w300491 (g + r)) : Prop := T.IsSymm ∧ w537918 (v918804 T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (w476996 T).map im = (v918804 T).map im * α

def w751117 : Prop := ∀ g M, w435135 g M → ∀ (c : w529675 g M) i j k l,
  v921748 (w924294 M) 100 fun v => w268332 M c (fun u => w544947 i u * w544947 j u * w544947 k u * w544947 l u) v / w744651 M v
def v208488 : Prop := (∀ g (v : w541248 g), w537918 (sym v) → v ∈ w583508 g) ∧ ∀ g M b, w299695.w767388 g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (w523590 Λ)) (T : (Λ → ℝ) → w541248 g),
    Fintype.card Λ = 2 * Fintype.card (w612121 g) ∧ w548221 L 10 (E 3 b) ∧ (∀ f ∈ L, w943200 f) ∧
    (∀ t, T t ∈ w583508 g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, w537918 (sym v) → v ∈ Set.range T) ∧
    (∀ p, w476770 L (E 3 b) fun t => T t p) ∧ ∀ a, w476770 L (E 4 b) fun t => w097175 M a (T t, 0)
def w722121 : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → w300491 (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ w451596 4 (w176816 I) ∧ Function.Injective Y ∧
  (∀ i j, w476770 (w176816 I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, w720778 (Y x)) ∧
  ∀ b, w731930 3 (g + 8) ≤ b → ∀ T, w623087 b T → T ∈ Set.range Y
def w496632 : Prop := ∀ g (τ : w541248 g) (z : w217210 g) (w : ℂ) (α : Fin g → ℝ),
  (sym (w384715 τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (w384715 τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (w384715 τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (w384715 τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (w537918 (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |w580876 τ i j| + 1 ≤ w.im → w537918 (sym (w384715 τ z w)))
def w144527 : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : w541248 g × w217210 g), 0 < Λ → w043594 F → p.1 ∈ w624951 g →
  AnalyticAt ℂ (fun p : w541248 g × w217210 g => w942729 Λ a b (fun u => F u * w337609 p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : w541248 g × w217210 g => w942729 Λ a b (fun u => F u * w337609 p.2 u) p.1) p ξ =
    w942729 Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * w337609 p.2 u) p.1
def w070671 : Prop := ∀ g M, w435135 g M → ∀ v ∈ w583508 g, ∀ (z : w217210 g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → w385834 M 0 0 (w337609 ((2 * Real.pi * I) • z)) v ≠ 0
def w264051 : Prop := ∀ g r M (T : w300491 (g + r)) (k : w247873 g r M), T.IsSymm → w228282.co M T k =
  ex (v481252 k.1 ⬝ᵥ w821038 T *ᵥ v481252 k.1 / 2) * w268332 M k.2 (w337609 ((2 * Real.pi * I) • w476996 T *ᵥ v481252 k.1)) (w074208 (v918804 T))
def w875138 : Prop := ∀ g M, w435135 g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → w541248 g × w217210 g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, w071842 M (w066881 M) (g + 1) (den a) ∧ ∀ p ∈ w504786 g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a) (w504786 g M) ∧ ∀ ξ,
    w071842 M (Sum.elim (w066881 M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a) p ξ
def w482878 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def w394847 : Prop := ∀ g M (K : ℕ), w435135 (g + 1) M → 2 * K < M → ∀ a : w463224 g M,
  ∃ (Φ : w541248 (g + 1) × ℝ → ℂ) (c : w463224 (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ w583508 g → (∃ l : ℝ, w384715 τ z (w + l * I) ∈ w624951 (g + 1)) → ContDiffAt ℝ 1 Φ (w384715 τ z w, 0) ∧
      Φ (w384715 τ z w, 0) = ex (K ^ 2 * w / 2) * w097175 M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, w384715 τ z (w + l * I) ∈ w624951 (g + 1) → Φ (w384715 τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * w097175 M d (w384715 τ z (w + l * I), 0)
def w719631 : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (w523590 Λ)) (L' : List (w523590 I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → w929030 I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → w548221 L c b → (∀ u ∈ L, w943200 u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, w476770 L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, w476770 (w176816 I) b fun x => Y q k x j) →
  (∀ q a, (w476770 L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, w818587 (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (w176816 I) φ L' → w548221 L' (c + 3) b
def w970277 (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (w523590 I)) (K : w920401.w263970 14)
  (Y : (I → ℝ) → w300491 (g + r)) (s : w929030 I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (w920401.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ w982834 g r ∧ s t ≠ 0) ∧
  (∀ p, w623087 b p → p ∈ Set.range Y) ∧ (∀ i j, w476770 L b' fun t => Y t i j) ∧ ∀ k, w476770 L b' fun t => s t * w228282.co M (Y t) k
def w216203 : Prop := ∀ g r M b R, w299695.w767388 (g + 1) M b → b ≤ R → g + r ≤ R → w970277 g r M R (E 8 R)
def w076554 : Prop := v208488 → w722121 → w496632 → w070671 → w264051 → w875138 → w394847 → w719631 → w216203
def w879594 : Prop := (∀ g M, v080436 5 g M → w299695.w767388 g M (E 20 M)) → w264051 → w144527 → w216203 → w804152

end w056784.C
