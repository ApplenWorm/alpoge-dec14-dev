import P.M02744
import P.M02584
import P.M25243

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

variable {g M : ℕ}

theorem w935416 (b : w529675 (Fin g) M) (t : Option (w574215 g)) :
    ∃ B, w787938 {ξ | w421579 (v348260 M ξ)} B fun ξ => M ^ 2 * w769181 (v348260 M ξ) (v749107 b) t := by
  have key := w397289 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => w356441 (v749107 b) l q.1.1 * w356441 (v749107 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [w396817, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (w877232 h.2 (v749107 b) []).of_norm
    | some q => simpa using (w877232 h.2 (v749107 b) [q.1.1, q.1.2]).of_norm

private theorem w454227 (hM : M ≠ 0) (b : w529675 (Fin g) M) : IsOfFinOrder (w855666 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, w864774 b⟩

private theorem v697191.w595310 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.w033751 b⟩

theorem v697191.w839617 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    ∃ B, w787938 {ξ | w421579 (v348260 M ξ)} B fun ξ => s.null (v348260 M ξ) b := by
  refine ⟨_, (((w048753 g M (s.map b) none).v319878 (w454227 hM (s.map b))).v319878
    (s.w595310 hM b)).congr fun ξ hξ => ?_⟩
  rw [v697191.null, w360781 hξ.1, w722466 hξ.1, Option.elim_none, one_mul]

theorem v697191.w400264 (hM : M ≠ 0) (s : v697191 g M) (f : Frame g M) :
    ∃ B, w787938 {ξ | w421579 (v348260 M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (w574215 g))) * s.v489398 (v348260 M ξ) f := by
  choose B hB using fun q : Option (w574215 g) × Option (w574215 g) =>
    w935416 (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have w557112 := w787938.det (F := fun ξ => of fun i j => M ^ 2 * w769181 (v348260 M ξ) (v749107 (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.w595310 hM _
  have h2 : IsOfFinOrder (∏ i, w855666 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => w454227 hM _
  refine ⟨_, (((w557112.v319878 h2).v319878 h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * w769181 (v348260 M ξ) (v749107 (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => w769181 (v348260 M ξ) (v749107 (s.map (f i))) j := rfl
  rw [e, det_smul, v697191.v489398, w282201 hξ, w283965]
  simp only [Function.comp]
  ring

end w595962
