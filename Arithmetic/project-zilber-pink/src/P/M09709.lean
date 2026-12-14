module

public import P.M89110
import P.M44549

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.v767560.w449347
variable {X : Type*} [MetricSpace X] [v767560 X]

section w547868
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem w783880 (z : X) : dist z (w831868 s w x) ^ 2 + ∑ i ∈ s, w i * dist (w831868 s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (w347074 s w x).choose_spec h0 h1 z

theorem w074484 (z : X) :
    ∑ i ∈ s, w i * dist (w831868 s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [w783880 s w x h0 h1 z, sq_nonneg (dist z (w831868 s w x))]

theorem w283922 {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (w831868 s w x) (x i) ^ 2) :
    b = w831868 s w x :=
  w481718 (by linarith [w783880 s w x h0 h1 b])

theorem w273300 {K : Set X} (hK : w248633 K) (hx : ∀ i ∈ s, x i ∈ K) : w831868 s w x ∈ K := by
  have hp := w158376 hK (w831868 s w x)
  have h : proj K (w831868 s w x) = w831868 s w x := by
    refine w283922 s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (w831868 s w x) (proj K (w831868 s w x)))]
  rw [← h]
  exact hp.1

theorem w864220 {Y : Type*} [MetricSpace Y] [v767560 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (w831868 s w x) = w831868 s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := w273300 s w (fun i => f (x i)) h0 h1 (w633440 hf) fun i _ => ⟨x i, rfl⟩
  refine w283922 s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact w074484 s w x h0 h1 c

theorem w822073 (y : ι → X) :
    dist (w831868 s w x) (w831868 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := w783880 s w x h0 h1 (w831868 s w y)
  have hy := w783880 s w y h0 h1 (w831868 s w x)
  have key : ∑ i ∈ s, w i * (dist (w831868 s w y) (x i) ^ 2 + dist (w831868 s w x) (y i) ^ 2 -
      dist (w831868 s w x) (x i) ^ 2 - dist (w831868 s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (w831868 s w x) (w831868 s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [w098123 (w831868 s w x) (w831868 s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (w831868 s w x) (w831868 s w y) * dist (x i) (y i)) =
      2 * dist (w831868 s w x) (w831868 s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (w831868 s w y)] at hx
  refine w878416 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem w847686 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    w831868 t (fun k => w (e k)) (fun k => x (e k)) = w831868 s w x := by
  have w918091 : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have w860464 : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine w283922 s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact w074484 t (fun k => w (e k)) (fun k => x (e k)) w918091 w860464 (w831868 s w x)

end w547868

end w357961.v767560.w449347
