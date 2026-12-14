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
  ⟨v354363.w280694 (hf.w412887 hQ h).w719132.some⟩

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q)
theorem w213857 {x : w142571 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [v556251.w033000 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem w127966 {x : w142571 N} (hx : Q x) (hf : v602443 Q f) (ϑ : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-ϑ) (R.U x)) = ϑ := by
  simpa [w911996.v930599, v747052.Sub.w713425] using (R.value (w911996.v930599 (fun _ : Unit => x) fun _ => ϑ)
    (w911996.w120854 (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem w767111 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ R.T.w857491 (-β') (R.U x')) = f (w911996.v224196 x β x' β') := by
  rw [← R.value _ (w911996.w372783 hx hx' β β'), v747052.Sub.w824857]
  simp [w911996.v224196, v747052.Sub.w872269]
theorem w000566 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.w857491 (-ϑ) (R.U x'))).toReal = f (w911996.v908891 x x' ϑ) - ϑ := by
  have e := R.w767111 hx hx' 0 ϑ
  rw [neg_zero, v556251.w033000 (R.mem x hx), hf.w893381 hx hx', sub_zero, add_zero] at e
  rw [v556251.w377411 (R.w213857 hx) (v556251.w366062 _ (R.w213857 hx')), e, R.w127966 hx' hf]
private theorem w964225 {x : w142571 N} (hx : Q x) (s : ℝ) :
    (w529494.shift s (⟨_, R.w213857 hx⟩ : R.T.L Unit)).1 = R.T.w857491 (-s) (R.U x) := by
  have e := R.T.w056433 (-s) ⟨_, R.w213857 hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem v583211 {x : w142571 N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.w213857 hx⟩ : R.T.L Unit) ≤ w529494.shift s ⟨_, R.w213857 hx⟩ := by
  exact ((v556251.w033000 (R.mem x hx)).symm.le.trans (v556251.w884251 (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.w964225 hx s).ge
private theorem w959058 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) (r : ℝ) :
    w919496.rel (⟨_, R.w213857 hx⟩ : R.T.L Unit) (w529494.shift r ⟨_, R.w213857 hx'⟩) = f (w911996.v908891 x x' r) - r := by
  have m := w738040.w384816 (⟨_, R.w213857 hx⟩ : R.T.L Unit) (w529494.shift r ⟨_, R.w213857 hx'⟩)
  have e := R.w000566 hx hx' hf r
  rw [v556251.w377411 (R.w213857 hx) (v556251.w366062 _ (R.w213857 hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.w964225 hx'] at m
  change R.T.tow738040.w907786 (R.U x) - R.T.tow738040.w907786 (R.U x ⊓ (w529494.shift r _ : R.T.L Unit).1) = _
  rw [R.w964225 hx']
  linarith
private theorem w457911 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hf : v602443 Q f) {d : ℝ}
    (h : ∀ r, f (w911996.v908891 x x' r) - r ≤ w480239 d r) : IntegrableOn (fun r =>
      w919496.rel (⟨_, R.w213857 hx⟩ : R.T.L Unit) (w529494.shift r ⟨_, R.w213857 hx'⟩)) (Set.Ioi 0) := by
  refine w515077 (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (w919496.w472769 (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, w529494.shift_add]
    exact (w529494.shift r).monotone (R.v583211 hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (w919496.w472769 inf_le_left)
  · exact (R.w959058 hx hx' hf r).trans_le (h r)
include hQ in
theorem w903584 (hf : v602443 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → w142571.w882850 I x x' →
      f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ) {x : w142571 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tow738040.w907786 (R.U x) = 0 := by
  have hb : (w529494.base : R.T.L Unit) = ⟨_, R.w213857 hQ.zero⟩ :=
    Subtype.ext ((v747052.Sub.w972527 R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.w213857 hx⟩, fun s hs => R.v583211 hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.w457911 hx hQ.zero hf fun r => (hQ.w762187 hp hx r).1
  · exact hb ▸ R.w457911 hQ.zero hx hf fun r => (hQ.w762187 hp hx r).2
  · simpa [v556251.w033000 (R.mem x hx)] using R.w127966 hx hf 0
include hQ in
theorem w828406 (h : w887255 Q J Δ) (hf : v354363 Q J f) {x : w142571 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tow738040.w907786 (R.U x) = 0 :=
  R.w903584 hQ hf.w727006 (fun I x x' ϑ => v354363.w164370 h hf I x x' ϑ) hx
include hQ in
private theorem w033209 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.tow738040.w907786 (R.T.w247121 φ (v747052.Sub.v814383 s.v fun i => R.T.w857491 (-s.β i) (R.U (s.x i)))) = f (s.w247121 φ) := by
  rw [← R.value _ (w911996.w787952 hQ.zero hx φ)]
  have e : (fun i => R.T.w857491 (-(s.w247121 φ).β i) (R.U ((s.w247121 φ).x i))) =
      Sum.elim (fun i => R.T.w857491 (-s.β i) (R.U (s.x i))) fun _ => R.T.w857491 φ R.T.o := by
    funext i; rcases i with i | i <;> simp [w911996.w247121, R.U_zero]
  rw [e, show (s.w247121 φ).v = Matrix.fromCols s.v 1 from rfl, v747052.Sub.w031894, v747052.Sub.w698447, v556251.w247121,
    v556251.w943659 _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem w897175 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = w142571.v665726 ∧ x' a = w142571.v665726) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (β : κ → ℝ),
      w803745 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w573381 : w446596 v) (a : κ → w568087) (β : κ → ℝ) :
    R.T.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.T.w857491 (c * β i) (R.U (x' (a i)))) =
      c * R.T.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.T.w857491 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : w568087 → w142571 N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      v747052.Sub.v814383 v (fun i => R.T.w857491 (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.tow738040.w119062 w573381 fun i => v556251.w366062 _ (R.w213857 (hy _))
  have key : ∀ φ, R.T.tow738040.w907786 (R.T.w247121 (c * φ) (v747052.Sub.v814383 v fun i => R.T.w857491 (c * β i) (R.U (x' (a i))))) =
      c * R.T.tow738040.w907786 (R.T.w247121 φ (v747052.Sub.v814383 v fun i => R.T.w857491 (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.w033209 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.w033209 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : w803745 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [w911996.w247121]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [w911996.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((v556251.w078413 (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((v556251.w078413 (mem x hx _)).const_mul c)
include hQ in
theorem w677320 (hf : v602443 Q f) :
    ∃ a : R.T.w696799 (w354531 N), ∀ (g : w354531 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim w142571.v665726 Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.w677320 _ R.gen (Γ := w354531 N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [w142571.w194015])
    (fun g h p => by simp [w142571.move_mul]) (fun g ρ κ _ _ v p w573381 => by
      simpa using R.w897175 hQ (fun o : Option {x // Q x} => o.elim w142571.v665726 Subtype.val)
        (fun o => (o.elim w142571.v665726 Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, w142571.w903153 _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v w573381 (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨w142571.v665726, hQ.zero⟩, 0), by simp [R.U_zero, v556251.w033000 ho], fun g => by
      simp [w142571.w903153, R.U_zero, v556251.w033000 ho]⟩
    (fun t p => ⟨(p.1, t + p.2), v556251.w571527 _ _ (R.mem _ p.1.2),
      fun g => v556251.w571527 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [v556251.w033000 (R.mem _ hx), v556251.w033000 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : w911996 N Unit Bool, s.v225906 Q → (s.w680292 true q t).v225906 Q → f (s.w680292 true q t) = f s)
include H
include hQ
private theorem w187144 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ (R.T.w857491 (-(β' + t)) (R.U x')).smul q) =
      R.T.tow738040.w907786 (R.T.w857491 (-β) (R.U x) ⊔ R.T.w857491 (-β') (R.U x')) := by
  have w573381 : ((w911996.v224196 x β x' β').w680292 true q t).v225906 Q :=
    ⟨fun b => by cases b <;> simpa [w911996.w680292, w911996.v224196], fun _ => ⟨false, fun _ => by simp [w911996.w680292, w911996.v224196]⟩⟩
  rw [R.w767111 hx hx', ← H _ (w911996.w372783 hx hx' β β') w573381, ← R.value _ w573381, v747052.Sub.w824857]
  simp [w911996.w680292, w911996.v224196, v747052.Sub.w872269, v747052.Sub.w627997, v747052.Sub.v042732]
private theorem w681814 {x : w142571 N} (hx : Q x) : R.T.w633124 q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.w857491 (-t) (R.U x)).smul q ∈ R.T.C Unit := v556251.w808648 q (R.T.w647272 _ _ hU)
  have le : (R.T.w857491 (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.w187144 hQ H hx hx 0 0
    simp only [neg_zero, zero_add, v556251.w033000 hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.w857491 (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, v747052.Sub.v042732]
      exact R.T.w429455 _ _ (v556251.w366062 _ (R.w213857 hx)) _ (R.w213857 hx)
    exact le_sup_right.trans (v556251.w507113 (R.w213857 hx) hAB le_sup_left v.le).ge
  have e : (R.T.w857491 (-t) (R.U x)).smul q = R.U x := le_antisymm le (v556251.w733473 hU hA fun φ => by
    refine (v556251.w460724 _ _).trans (v556251.w507113 (v556251.w919793 _ hA) (v556251.w919793 _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.w187144 hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, v556251.w033000 hU, R.U_zero] at v
    simp only [v556251.w247121, v747052.Sub.w972527, sup_comm _ (R.T.w857491 (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.w857491 t) e, v556251.w679642 t q (R.T.w647272 _ _ hU), ← v556251.w571527 _ _ hU, add_neg_cancel,
    v556251.w033000 hU]
private theorem w504024 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.w857491 t S :=
  (v556251.w633124.w246728 (R.U_zero ▸ R.w681814 hQ H hQ.zero) R.gen
    (fun p => (R.w681814 hQ H p.1.2).w857491 p.2) hS).eq
end Scalar
end w733841
theorem w733841.w391798 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 Q (Δ ℓ)) (hQ : w518198 Q) (h : w887255 Q J Δ) :
    R.T.v001542 ℓ :=
  v556251.w815958 (fun _ hS => R.w504024 hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.w071617.prime ℓ hℓ s true hs hs') hS) hℓ
theorem w733841.w312937 (R : w733841 Q J) (hQ : w518198 Q) (h : w887255 Q J Δ) : R.T.w693797 := by
  intro ι _ _ S hS q hq
  rw [← v747052.Sub.v042732, R.w504024 hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, v556251.w033000 hS]
set_option linter.unusedVariables false in
theorem v354363.v796781 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (x' : κ → w142571 N) (hs : s.v225906 Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (w911996.v908891 (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.w727006.w678351 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.w727006.w292087 (hx' i) (hs.1 i), hf.w727006.w893381 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (w911996.w372783 (hs.1 i) (hx' i) 0 0)

end w357961
