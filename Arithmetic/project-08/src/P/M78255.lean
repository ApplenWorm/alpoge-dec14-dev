module

public import P.M24562
import P.M98790
import P.M04108
import P.M60324
import P.M80932

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [w855532 N] [DecidableEq N]

theorem w903466.w167761 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have w755921 : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [w903466.v039638, NNReal.coe_ofNat]
    ring
  rw [box, mid, w903466.w773943 _ _ _ (by norm_num)]
  exact w626702 (by norm_num) (by rw [w755921, dist_comm, h₁]) (by rw [h₂, ← w755921]; norm_num)
theorem w159699.v075138 {K : Type} [Field K] {M : w322504.{u} K} (hm : M.v296260 = 1) {Q : w142571 N → Prop}
    (hQ : w518198 Q) {F : w142571 N → M.F} (h : w159699 Q F) :
    F w142571.v665726 = 0 ∧ (∀ x, Q x → (F x).v463997 = 0 ∧ w225675 (F x) = x.norm ∧
      (∀ b, w322504.w553964 ((F x).step b) = w228818 x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.v563462 ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → w142571.w882850 I x x' →
      w530770 (F x) (F x') = w142571.w401833 I x x' ∧ dist (F x) (F x') = w142571.w368385 I x x' ∧
      ∀ ϑ, w445076 F (w911996.v908891 x x' ϑ) = ϑ + w480239 (w142571.w368385 I x x') ϑ := by
  refine ⟨w792033.w646749 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨w792033.w360990 h hx hx' hc, w792033.v930172 h hx hx' hc, w792033.w502556 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨w792033.w499633 h hx hI, w792033.w362796 h hx hI, w792033.w818045 h hx hI, fun _ => w792033.w414092 h hQ hx⟩
private theorem w928342 {I : Finset N} {x : w142571 N} (hx : x.v887503) (h : x.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    (x.lift ϱ I).v887503 :=
  ⟨⟨I, h.lift w041845⟩, fun t ht => by
    rw [w142571.lift, ite_eq_left ht, w142571.v377247, hx.2 _ (by linarith), bot_sup_eq, w889567.w918819]⟩
theorem w915910.w022636 (m : w915910 N) {I : Finset N} {x : w142571 N} (hx : x.v887503) (h : x.w892331 I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (w142571.F (w253013 I))) ⊞₂ m.F x := by
  have below := (h.w628933 ϱ.2 le_rfl).1
  have top := (h.w628933 le_rfl le_rfl).2.1
  rw [h.v038501] at below top
  exact w792033.w066543 m.normal (w928342 hx h ϱ.2) hx (w142571.w687185 (I := I) le_rfl) below
    (h.w628933 ϱ.2 le_rfl).2.1 top fun u hu => w142571.w958102 h hu ϱ.2
theorem w915910.rep (m : w915910 N) : v208099 w142571.v887503 (w445076 m.F) m.M m.F :=
  ⟨m.mass, (w159699.v075138 m.mass w348829 m.normal).1, fun _ _ => rfl⟩
private theorem w915910.w537369 (m : w915910 N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : w911996 N ρ κ)
    (g : Equiv.Perm (v257026 N)) (hs : ∀ i, (s.x i).v887503) (hg : w663204 g) :
    w445076 m.F (s.w809305 (w142571.move g)) = w445076 m.F s := by
  rw [w694990, w694990]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem w915910.w836087 (m : w915910 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : w911996 N ρ κ) (I I' : Finset N) (x' : w142571 N) (hs : s.v225906 w142571.v887503) (on : s.w662836 I) (hx' : x'.v887503)
    (w937026 : x'.w892331 I') (hd : Disjoint I I') : w445076 m.F (s.w809305 fun x => x.add x') = w445076 m.F s := by
  have box := w792033.w600179 m.mass hs.2 (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', w937026, rfl⟩) s.β
  rw [w792033.w499633 m.normal hx' w937026, mul_zero, add_zero] at box
  rw [w694990, w694990, ← box]
  simp only [w911996.w809305, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) w937026 hd]
private theorem w915910.w727006 (m : w915910 N) : v602443 w142571.v887503 (w445076 m.F) where
  add := w081485 m.mass _ _
  diag x β hx := by
    rw [w694990]
    refine (w933597 m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (w911996.v930599 x β).x j = x j from rfl, w792033.w499633 m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := w476478 m.mass _ _
  w881442 := w290060 m.mass _ _
  move s g hs := m.w537369 s g hs.1
  context := m.w836087
  raise := w521938 m.mass _ _
theorem w915910.w218559 (m : w915910 N) : w887255 w142571.v887503 (w445076 m.F) m.Δ where
  w727006 := m.w727006
  w071617 := m.w071617
  unit s i q hq _ _ := w208576 m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).v563462 ξ) = ξ • m.F (s.x i) := fun i =>
      w792033.w414092 m.normal w348829 (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [w694990, w694990, ← w564987 m.mass hs.2]
    simp only [w911996.v563462, smul]
  convex s hs := (w671240 m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (w694990 m.F (s.w232864 β)).symm
  pair _ _ _ ϑ hx hx' hc := w792033.w502556 m.normal m.mass hx hx' hc ϑ

theorem w641732 {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (w513829 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ w492976 v sh w ∧
      d i ≤ w082968 v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ w492976 v sh w ∧ d' ≤ w082968 v w := by
  refine w792033.w233922 (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (w513829 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem w640246 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, w492976 v sh w → w082968 v w ≤ C :=
  let ⟨C, hC⟩ := w792033.w695471.bddAbove_image (w792033.w145854 v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, w792033.w226348 h, rfl⟩⟩
theorem w613016 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : w492976 (fun _ _ => 1) sh w) :
    w082968 (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [w082968, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem v602443.w699726 {Q : w142571 N → Prop} {f : w473935 N} (h : v602443 Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (c : ρ → κ) (hs : s.v225906 Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [w911996.v930599, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end w357961
