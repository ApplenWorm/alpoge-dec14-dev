module

public import P.M21843
import P.M58714
import P.M29283

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N}

theorem w714102 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) : Nonempty (w733841 Q f) :=
  (hf.w412887 hQ h).w719132.map v354363.w280694

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q)
theorem w213857 {x : w142571 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [v556251.w033000 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem w127966 {x : w142571 N} (hx : Q x) (hf : v602443 Q f) (ϑ : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-ϑ) (R.U x)) = ϑ := by
  have := R.value (w911996.v930599 (fun _ : Unit => x) fun _ => ϑ) (w911996.w120854 (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [w911996.v930599, v747052.Sub.w713425] using this
private theorem w767111 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ R.T.w857491 (-β') (R.U x')) = f (w911996.v224196 x β x' β') := by
  rw [← R.value _ (w911996.w372783 hx hx' β β'), v747052.Sub.w824857]
  exact congrArg _ (congrArg₂ _ (v747052.Sub.w872269 _).symm (v747052.Sub.w872269 _).symm)
theorem w000566 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.w857491 (-ϑ) (R.U x'))).toReal = f (w911996.v908891 x x' ϑ) - ϑ := by
  have := R.w767111 hx hx' 0 ϑ
  rw [neg_zero, v556251.w033000 (R.mem x hx)] at this
  rw [v556251.w377411 (R.w213857 hx) (v556251.w366062 _ (R.w213857 hx')), this, R.w127966 hx' hf]
  rfl
private theorem w959058 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) (r : ℝ) :
    w919496.rel (⟨_, R.w213857 hx⟩ : R.T.L Unit) (w529494.shift r ⟨_, R.w213857 hx'⟩) = f (w911996.v908891 x x' r) - r := by
  have e : (w529494.shift r ⟨_, R.w213857 hx'⟩ : R.T.L Unit) = ⟨_, v556251.w366062 (-r) (R.w213857 hx')⟩ :=
    Subtype.ext ((R.T.w056433 (-r) ⟨_, R.w213857 hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := w919496.w391512 (⟨_, R.w213857 hx⟩ : R.T.L Unit) ⟨_, v556251.w366062 (-r) (R.w213857 hx')⟩
  rw [← R.w000566 hx hx' hf, v556251.w377411 (R.w213857 hx) (v556251.w366062 _ (R.w213857 hx')), e, w919496.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem w457911 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) {d : ℝ}
    (h : ∀ r, f (w911996.v908891 x x' r) - r ≤ w480239 d r) : IntegrableOn (fun r =>
      w919496.rel (⟨_, R.w213857 hx⟩ : R.T.L Unit) (w529494.shift r ⟨_, R.w213857 hx'⟩)) (Set.Ioi 0) := by
  simp only [R.w959058 hx hx' hf]
  refine w515077 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.w848903 hx hx' r)) h
  simp only [← R.w000566 hx hx' hf]
  exact ENNReal.toReal_mono (v556251.w986126 (R.w213857 hx) (v556251.w366062 _ (R.w213857 hx')))
    (R.T.w895721 _ (v556251.w884251 (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem w903584 (hf : v602443 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → w142571.w882850 I x x' →
      f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ) {x : w142571 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tow738040.w907786 (R.U x) = 0 := by
  have e : (w529494.base : R.T.L Unit) = ⟨_, R.w213857 hQ.zero⟩ :=
    Subtype.ext ((v747052.Sub.w972527 _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.w213857 hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := v556251.w884251 (neg_nonpos.2 hs) (R.mem x hx)
    rwa [v556251.w033000 (R.mem x hx), R.T.w056433 (-s) ⟨_, R.w213857 hx⟩, neg_neg] at this
  · exact e ▸ R.w457911 hx hQ.zero hf fun r => (hQ.w762187 hp hx r).1
  · exact e ▸ R.w457911 hQ.zero hx hf fun r => (hQ.w762187 hp hx r).2
  · simpa only [neg_zero, v556251.w033000 (R.mem x hx)] using R.w127966 hx hf 0
include hQ in
theorem w828406 (h : w887255 Q J Δ) (hf : v354363 Q J f) {x : w142571 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tow738040.w907786 (R.U x) = 0 :=
  R.w903584 hQ hf.w727006 (hf.w164370 h) hx
include hQ in
private theorem w033209 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.tow738040.w907786 (R.T.w247121 φ (v747052.Sub.v814383 s.v fun i => R.T.w857491 (-s.β i) (R.U (s.x i)))) = f (s.w247121 φ) := by
  rw [← R.value _ (w911996.w787952 hQ.zero hx φ), v556251.w247121, v556251.w943659 _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← v747052.Sub.w698447, ← v747052.Sub.w031894]
  congr 2
  funext i
  cases i <;> simp [w911996.w247121, R.U_zero]
include hQ in
theorem w897175 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = w142571.v665726 ∧ x' a = w142571.v665726) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (β : κ → ℝ),
      w803745 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w573381 : w446596 v) (a : κ → w568087) (β : κ → ℝ) :
    R.T.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.T.w857491 (c * β i) (R.U (x' (a i)))) =
      c * R.T.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.T.w857491 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.tow738040.w119062 w573381 fun i => v556251.w366062 (β i) (R.w213857 (hx (a i)))
  have hL' := R.T.tow738040.w119062 w573381 fun i => v556251.w366062 (c * β i) (R.w213857 (hx' (a i)))
  refine tendsto_nhds_unique ((v556251.w078413 hL').comp (tendsto_id.const_mul_atTop hc))
    (((v556251.w078413 hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.w033209 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.w033209 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (w911996.w787952 (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, w911996.w247121]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem w677320 (hf : v602443 Q f) :
    ∃ a : R.T.w696799 (w354531 N), ∀ (g : w354531 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.w677320 _ R.gen
    (fun (g : w354531 N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α w573381 => by
      simpa only [one_mul] using R.w897175 hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, w142571.w903153 _⟩ 1
        (fun v a β w573381 => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, w573381⟩ g.2)
        one_pos v w573381 (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (v556251.w033000 (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [w142571.w903153]
      exact (v556251.w033000 (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), v556251.w571527 _ _ (R.mem _ p.1.2),
      fun g => v556251.w571527 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [v556251.w033000 (R.mem _ hx), v556251.w033000 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : w911996 N Unit Bool, s.v225906 Q → (s.w680292 true q t).v225906 Q → f (s.w680292 true q t) = f s)
include H
private theorem w187144 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ (R.T.w857491 (-(β' + t)) (R.U x')).smul q) =
      R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ R.T.w857491 (-β') (R.U x')) := by
  have hs := w911996.w372783 hx hx' β β'
  have hs' : ((w911996.v224196 x β x' β').w680292 true q t).v225906 Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.w767111 hx hx', ← H _ hs hs', ← R.value _ hs', v747052.Sub.w824857, v747052.Sub.v042732, ← v747052.Sub.w627997]
  simp [w911996.w680292, w911996.v224196, v747052.Sub.w872269]
include hQ
private theorem w681814 {x : w142571 N} (hx : Q x) : R.T.w633124 q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.w213857 hx
  have hA := v556251.w808648 q (R.T.w647272 (-t) _ hC)
  have h₁ : (R.T.w857491 (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.w187144 H hx hx 0 0
    rw [neg_zero, zero_add, v556251.w033000 hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (v556251.w507113 hL
      (R.T.w429455 _ _ (v556251.w366062 _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.w857491 (-t) (R.U x)).smul q := v556251.w733473 hC hA fun φ => by
    have e := R.w187144 H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, v556251.w033000 hC, R.U_zero, ← v747052.Sub.w972527 R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (v556251.w507113 (v556251.w919793 φ hA) (v556251.w919793 φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [v556251.w679642 _ _ (R.T.w647272 _ _ hC), ← v556251.w571527 _ _ hC, add_neg_cancel, v556251.w033000 hC]
private theorem w504024 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.w857491 t S :=
  ((R.U_zero ▸ R.w681814 hQ H hQ.zero : R.T.w633124 q t R.T.o).w246728 R.gen
    (fun p => (R.w681814 hQ H p.1.2).w857491 p.2) hS).eq
end Scalar
end w733841
theorem w733841.w391798 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 Q (Δ ℓ)) (hQ : w518198 Q) (h : w887255 Q J Δ) :
    R.T.v001542 ℓ :=
  v556251.w815958 (fun _ hS => R.w504024 hQ (fun s => h.w071617.prime ℓ hℓ s true) hS) hℓ
theorem w733841.w312937 (R : w733841 Q J) (hQ : w518198 Q) (h : w887255 Q J Δ) : R.T.w693797 := by
  intro ι _ _ S hS q hq
  rw [← v747052.Sub.v042732, R.w504024 hQ (fun s => h.unit s true q hq) hS, v556251.w033000 hS]
set_option linter.unusedVariables false in
theorem v354363.v796781 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (x' : κ → w142571 N) (hs : s.v225906 Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (w911996.v908891 (s.x i) (x' i) 0) := by
  have := hf.w727006.w678351 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.w727006.w292087 (hx' i) (hs.1 i), hf.w727006.w893381 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (w911996.w372783 (hs.1 i) (hx' i) _ _)

end w357961
