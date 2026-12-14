module

public import P.M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.v024065
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [w903466 X] [v767560 X]

def v804236 (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  w381257 s fun j => if j ∈ A then u j else 0

theorem w316389 (l : List σ) (v : σ → X) (z : X) (w573381 : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [w573381 a List.mem_cons_self, ih fun j hj => w573381 j (List.mem_cons_of_mem a hj), w305512]

theorem w924034 (s : Finset σ) (u : σ → X) (n : ℕ) :
    v804236 s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold v804236 w381257
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, w316389]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem w931099 (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (w424931 : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [w903466 Y] [v767560 Y] (u : σ → Y),
        v804236 s u (insert k A) = u k ⊞₂ v804236 s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have w005494 : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at w005494
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 w005494).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have w099518 : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have w627888 : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [w627888]
      refine w424931 _ _ hsub w099518 hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← w627888, w924034, w924034, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem w814935 (s : Finset σ) (u : σ → X) : v804236 s u ∅ = 0 := by
  unfold v804236 w381257
  exact w316389 _ _ _ fun j _ => by simp

theorem w098959 (s : Finset σ) (u : σ → X) : v804236 s u s = w381257 s u := by
  unfold v804236
  exact w660159 fun i hi => by simp [hi]

theorem w178441 (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, w530770 z (u j) ≤ w530770 z (w381257 s u) := by
  rw [← w098959 s u]
  refine w931099 s (fun A => ∑ j ∈ A, w530770 z (u j) ≤ w530770 z (v804236 s u A)) ?_ ?_
  · simp [w814935]
  · intro A k _ _ w976842 w759487 hQ
    show ∑ j ∈ insert k A, w530770 z (u j) ≤ w530770 z (v804236 s u (insert k A))
    rw [Finset.sum_insert w976842, w759487 X u]
    linarith [w828581 z (u k) (v804236 s u A)]

theorem w765001 (s : Finset σ) (u v : σ → X) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← w098959 s u, ← w098959 s v]
  refine w931099 s (fun A => dist (v804236 s u A) (v804236 s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [w814935]
  · intro A k _ _ w976842 w759487 hQ
    show dist (v804236 s u (insert k A)) (v804236 s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert w976842, w759487 X u, w759487 X v]
    linarith [w933315 (u k) (v804236 s u A) (v k) (v804236 s v A)]

end w920300.w541013.v024065

end
