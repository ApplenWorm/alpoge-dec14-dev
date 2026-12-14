module

public import P.M20778
public import P.M16933

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace Liouville

theorem w061774 {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = w246940 l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, w082701, ht⟩ := (isCompact_closedBall (0 : v297605) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image w246940
  let e : w651222 → S := fun l => ⟨w246940 l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (w082701 _ h.choose_spec.1)⟩

theorem w632436 : Function.Injective w246940 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : v297605 => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [w246940] at h'

theorem w481362 (b c : Bool) : dist (w246940 (0, b)) (w246940 (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [w246940, Real.dist_eq]

variable {Λ : Type} {pos : Λ → v297605} {e : w651222 → Λ}

def w960977 (e : w651222 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem w044738 (he : ∀ l, pos (e l) = w246940 l) (b c : Bool) :
    w960977 e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => w632436 (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem w961654 (he : ∀ l, pos (e l) = w246940 l) (f : v412880 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, w960977 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.w147118 _ _) (h _ _ (w044738 he b c)) 2
    rwa [mul_pow, he, he, w481362] at this
  have hq := f.w098123 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.v866139 (e (1, true)) (e (0, false)), f.v866139 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem w355855 (f : v412880 Λ) (e : w651222 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (w156992 (w412903 Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have w713276 : w412903 Q ≠ 0 := fun h => by simpa [w412903] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (w372561 (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (v949032.sub' (fun _ q _ => q) fun z => by simp [w412903, w372561]) w713276).trans_eq ?_
  rw [f.w372561, sum_mul]
  rfl

theorem w474197 (F : Flat) {ι : Type} (l : ι → w048932 v297605) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (w781590 : ∀ i, 4 * (κ * (l i).v818434) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ),
      (∀ l, pos (e l) = w246940 l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : w048932 v297605) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.v818434 ≤ N →
        (∀ G : Flat, G.w078039 → G.w735106 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : v412880 Λ, f.w078039 → (∀ p q, w960977 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (w156992 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (w156992 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := v209279 κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN w573381 f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, w941003, w405861⟩ := hr Λ pos e he w724855.v233276 f hf hd h1.le
  have back : ∀ z : w048932 v297605, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.w185712 M →
      G.val z ≤ f.val (w156992 z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (w156992 z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.w596918 (x := w156992 z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.w749239, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (w156992 z.T (pos ∘ π ∘ z.y)) ≤ f.val (w156992 z.T (π ∘ z.y)) + κ * M :=
      w405861 (w156992 z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := w573381 G hG w941003 fun i => by
    have w911673 : F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).v818434 :=
      F.w596918 (x := l i) (l i).w099673 _ hκ.le fun u => by
        rw [F.w749239]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).w099673, h2 i, w781590 i]
  obtain ⟨A, hA, hA'⟩ := x.w099673
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end w357961
