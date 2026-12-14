module

public import P.M90956

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

structure v556251 extends w738040.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (tov747052.Sub ι)
  w455080 : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  w944867 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  w088030 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.v663963 t ∈ C ι
  w576429 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.w530411 T ∈ C (ι ⊕ κ)
  w857491 : ℝ → ∀ {ι : Type} [Fintype ι], tov747052.Sub ι → tov747052.Sub ι
  w647272 : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, w857491 t S ∈ C ι
  w056433 : ∀ t {ι} [Fintype ι] (A : L ι), w857491 t A.1 = (shift (-t) ι A).1
  w181628 : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, w857491 t S ≤ S
  w774946 : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, w857491 t S ⊔ w857491 φ (o.pow ι) = w857491 t (S ⊔ w857491 (φ - t) (o.pow ι))
  w830435 : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ w857491 φ (o.pow ι) ∈ L ι
  w317171 : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ w857491 φ (o.pow ι)) (T ⊔ w857491 φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → tov747052.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ w857491 n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ w857491 n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (w857491 (-φ) (o.pow ι)) + rel (w857491 φ (o.pow ι)) A) atTop (𝓝 0)

namespace v556251
variable (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.tov747052.Sub ι
abbrev X := T.tow738040.X
def v229830 (S : T.tov747052.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.w857491 t (T.o.pow ι) = T.w857491 t S
def v857391 (S : T.tov747052.Sub ι) : ℝ := (T.rel S (T.w857491 1 (T.o.pow ι))).toReal
def v498322 (S S' : T.tov747052.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def w247121 (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.w857491 φ (T.o.pow ι)
def w282760 (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.w857491 φ (T.o.pow ι))).toReal
def w622294 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def w171192 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def w891779 (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.w622294 s S then h.choose else ⊥
open Classical in
def v164534 (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.w171192 s S then h.choose else ⊥
def v609327 (S : T.Sub ι) : T.Sub ι := T.v164534 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.w857491 (-t) S)
def v001542 (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  v747052.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.w857491 (padicValInt ℓ q) S
def w693797 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  v747052.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end v556251

end w357961
