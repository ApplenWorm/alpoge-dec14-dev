import P.M18618
import P.M84837

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w395727)

namespace w639872

variable {A : v166225} {n : ℕ} (S : v501792 A n)

theorem w075866 : 0 ≤ S.w894435 := by
  have := S.w727006.nonneg
  unfold v501792.w894435
  positivity

theorem w953202 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.w682678}
    (hP : P ∈ S.W) (Z : 𝒜 → v936915) {w : σ → 𝒜 → A.v129527} (hw : w999350 P w) (p : ℝ) :
    S.w557519 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have w167635 : S.v749107 w 0 P E = 0 := by
    have h := (S.cont P hP).w515110.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have w418967 : A.w420401 P 0 = 0 := by
    have h := A.w817772 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [w167635, w418967, dist_self]

end w639872

open w639872 in
theorem w360583 : w176287 := by
  intro w869096 w351038 _ w389050 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD w926297
  classical
  have hK := w869096 S
  have w220495 : ∀ i, 0 ≤ D i + S.w894435 := fun i =>
    add_nonneg ((A.w285291 (hy i).1).trans (hy i).2.2) (w075866 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.w894435) ≤ S.w806956 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => w220495 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.v011500 (s.card * R) (∑ i ∈ s, (D i + S.w894435)) x ∧
      S.w953472 (m + s.card * S.w456622) fun P => (w999350 P w ∧ ∀ i, S.w557519 P Z w (a i) (y i) (e i) p) ∧
        S.w557519 P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.v159054)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨v166225.w152852.v665726, by simpa using w904492.w327685.v665726, by simp [A.w379477]⟩, ?_⟩
      refine hK.mono w926297 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using w953202 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, w287158⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.w392597 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have w440861 : S.w135607 x := ⟨fx, lx.mono hcard, w287158.trans (hsub s)⟩
      have w313712 : R ≤ S.w392597 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have w048050 : S.w135607 (y j) := ⟨(hy j).1, (hy j).2.1.mono w313712,
        (hy j).2.2.trans ((le_add_of_nonneg_right (w075866 S)).trans
          ((Finset.single_le_sum (fun i _ => w220495 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨w335265, -, w592256⟩ := w351038 S x (y j) w440861 w048050
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx w592256) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (w389050 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.v159054 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end w439130.w906888.w682013
