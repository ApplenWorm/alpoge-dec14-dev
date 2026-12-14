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
  obtain ⟨t, w082701, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : v297605) 1) hκ
  set S : Finset v297605 := ht.toFinset ∪ univ.image w246940
  let e : w651222 → S := fun l => ⟨w246940 l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have w752278 : ∀ p : v297605, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : v297605)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (w082701 hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using w752278
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem w632436 : Function.Injective w246940 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : v297605 => p 0) h
  have h1 := congrArg (fun p : v297605 => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [w246940]

theorem w481362 (b c : Bool) : dist (w246940 (0, b)) (w246940 (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [w246940, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → v297605} {e : w651222 → Λ}

def w960977 (e : w651222 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem w044738 (he : ∀ l, pos (e l) = w246940 l) (b c : Bool) : w960977 e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => w632436 (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem w961654 (he : ∀ l, pos (e l) = w246940 l) (f : v412880 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, w960977 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.w147118 ..) (h _ _ (w044738 he b c)) 2
    rwa [mul_pow, he, he, w481362, mul_comm] at h1
  have hq := f.w098123 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.v866139 (e (1, true)) (e (0, false)), f.v866139 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem w355855 (f : v412880 Λ) (e : w651222 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (w156992 (w412903 Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : v949032 (w412903 Q) (w372561 (fun (i : Fin 2) b => ((i, !b) : w651222)) fun _ => Q) :=
    v949032.sub' (fun _ x _ => x) fun _ => by simp [w412903, w372561]
  refine (f.v163401 h e).trans_eq ?_
  rw [f.w372561, sum_mul]
  rfl

theorem w474197 (F : Flat) {ι : Type} (l : ι → w048932 v297605) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (w781590 : ∀ i, 4 * (κ * (l i).v818434) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → v297605) (e : w651222 → Λ)
      (π : v297605 → Λ), (∀ l, pos (e l) = w246940 l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : w048932 v297605) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.v818434 ≤ N →
        (∀ G : Flat, G.w078039 → G.w735106 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : v412880 Λ, f.w078039 → (∀ p q, w960977 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (w156992 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (w156992 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, w596202⟩ := v209279 κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN w573381 f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := w596202 Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : w048932 v297605) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.v818434 ≤ M →
      G.val z ≤ f.val (w156992 z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.w099673.mono hM
    have a := hle (w156992 z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.w596918 (x := w156992 z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.w749239, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (w156992 z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have w816495 : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).v818434 :=
      F.w596918 (l i).w099673 (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.w749239]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, w781590 i]
  linarith [w573381 G hG hG' w816495, below x N hx hN]

end Liouville

end w357961
