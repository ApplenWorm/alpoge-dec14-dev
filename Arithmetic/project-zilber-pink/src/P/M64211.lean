module

public import P.M53316
import P.M96164

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w158376 {K : Set X} (h : w248633 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  w449347.w158376 h x
theorem w441289 {K : Set X} (h : w248633 K) (x : X) : proj K x ∈ K :=
  w449347.w441289 h x
theorem w783880 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (w831868 s w x) ^ 2 + ∑ i ∈ s, w i * dist (w831868 s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  w449347.w783880 s w x h0 h1 z
theorem w655158 {K : Set X} (h : w248633 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  w449347.w655158 h x hy
theorem w024543 {K : Set X} (h : w248633 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  w449347.w024543 h hp hd
theorem w999090 {K : Set X} (h : w248633 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  w449347.w999090 h hx
theorem w260704 {K K' : Set X} (h : w248633 K) (h' : w248633 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  w449347.w260704 h h' hs hx
theorem w179507 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : w248633 K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  w449347.w179507 hf h x
theorem w576907 {K : Set X} (h : w248633 K) : LipschitzWith 1 (proj K) :=
  w449347.w576907 h
theorem w928693 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  w449347.w928693 x r h
theorem w642648 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : w248633 (MulAction.fixedPoints G X) :=
  w449347.w642648 h
theorem w019087 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, w248633 (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  w449347.w019087 h hK ne x
theorem w240175 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, w248633 (K n)) (hK : Monotone K) (x : X) : w248633 (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨w449347.w100737 h hK, w449347.w240175 h hK x⟩
theorem w545414 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : w248633 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  w449347.w545414 hK x r hx h
section w547868
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem w273300 {K : Set X} (hK : w248633 K) (hx : ∀ i ∈ s, x i ∈ K) : w831868 s w x ∈ K :=
  w449347.w273300 s w x h0 h1 hK hx
theorem w864220 {Y : Type*} [MetricSpace Y] [v767560 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (w831868 s w x) = w831868 s w fun i => f (x i) :=
  w449347.w864220 s w x h0 h1 hf
theorem w822073 (y : ι → X) :
    dist (w831868 s w x) (w831868 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  w449347.w822073 s w x h0 h1 y
theorem w847686 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    w831868 t (fun k => w (e k)) (fun k => x (e k)) = w831868 s w x :=
  w449347.w847686 s w x h0 h1 t e he
end w547868
theorem w304316 [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    w831868 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  w449347.w304316 y
end v767560

end w357961
