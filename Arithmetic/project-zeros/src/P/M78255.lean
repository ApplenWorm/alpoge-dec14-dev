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
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := v767560.w283495 ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, w903466.v039638] at cn
  have hw : w = v767560.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, w275544, ← w658576, smul_smul]
  norm_num
theorem w159699.v075138 {K : Type} [Field K] {M : w322504.{u} K} (hm : M.v296260 = 1)
    {Q : w142571 N → Prop} (hQ : w518198 Q) {F : w142571 N → M.F} (h : w159699 Q F) :
    F w142571.v665726 = 0 ∧ (∀ x, Q x → (F x).v463997 = 0 ∧ w225675 (F x) = x.norm ∧
      (∀ b, w322504.w553964 ((F x).step b) = w228818 x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.v563462 ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → w142571.w882850 I x x' →
      w530770 (F x) (F x') = w142571.w401833 I x x' ∧ dist (F x) (F x') = w142571.w368385 I x x' ∧
      ∀ ϑ, w445076 F (w911996.v908891 x x' ϑ) = ϑ + w480239 (w142571.w368385 I x x') ϑ := by
  refine ⟨w792033.w646749 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨w792033.w360990 h hx hx' hc, w792033.v930172 h hx hx' hc,
      w792033.w502556 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨w792033.w499633 h hx hI, w792033.w362796 h hx hI, w792033.w818045 h hx hI,
    fun ξ hξ => w792033.w414092 h hQ hx hξ⟩
private theorem w928342 {I : Finset N} {x : w142571 N} (hx : x.v887503) (h : x.w892331 I) {ϱ : ℝ}
    (w041845 : 0 ≤ ϱ) :
    (x.lift ϱ I).v887503 := by
  refine ⟨⟨I, h.lift w041845⟩, fun t ht => ?_⟩
  simp only [w142571.lift, ht, ite_true, w142571.v377247, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact w889567.w918819
theorem w915910.w022636 (m : w915910 N) {I : Finset N} {x : w142571 N} (hx : x.v887503) (h : x.w892331 I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (w142571.F (w253013 I))) ⊞₂ m.F x := by
  have yz := (h.w628933 le_rfl le_rfl).2.1
  have w961203 := (h.w628933 ϱ.2 le_rfl).1
  rw [h.v038501] at yz w961203
  exact w792033.w066543 m.normal (w928342 hx h ϱ.2) hx (w142571.w687185 le_rfl) w961203
    (h.w628933 ϱ.2 le_rfl).2.1 yz fun u hu => w142571.w958102 h hu ϱ.2
theorem w915910.rep (m : w915910 N) : v208099 w142571.v887503 (w445076 m.F) m.M m.F :=
  ⟨m.mass, (w159699.v075138 m.mass w348829 m.normal).1, fun _ _ => rfl⟩
private theorem w915910.w537369 (m : w915910 N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : w911996 N ρ κ) (g : Equiv.Perm (v257026 N)) (hs : ∀ i, (s.x i).v887503) (hg : w663204 g) :
    w445076 m.F (s.w809305 (w142571.move g)) = w445076 m.F s := by
  simp only [w694990, w083718, w704412, w911996.w809305, m.move _ _ _ g hs hg]
private theorem w915910.w836087 (m : w915910 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : w911996 N ρ κ) (I I' : Finset N) (x' : w142571 N) (hs : s.v225906 w142571.v887503)
    (on : s.w662836 I) (hx' : x'.v887503) (w937026 : x'.w892331 I') (hd : Disjoint I I') :
    w445076 m.F (s.w809305 fun x => x.add x') = w445076 m.F s := by
  have box := w792033.w600179 m.mass hs.2 (m.prod.v255836 hd) (v747052.w192405 _)
    (v747052.w192405 _) (fun i a => v747052.v968609.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => v747052.v968609.gen ⟨x', a, hx', w937026, rfl⟩) s.β
  simp only [w694990, w911996.w809305,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) w937026 hd]
  rw [box, ((w159699.v075138 m.mass w348829 m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem w915910.w727006 (m : w915910 N) : v602443 w142571.v887503 (w445076 m.F) := by
  refine ⟨w081485 m.mass _ m.F, fun x β hx => ?_, w476478 m.mass _ m.F,
    w290060 m.mass _ m.F, fun s g hs => m.w537369 s g hs.1, m.w836087,
    w521938 m.mass _ m.F⟩
  simp only [w694990, w911996.v930599, w933597 m.mass, zero_add,
    fun j => ((w159699.v075138 m.mass w348829 m.normal).2.1 (x j) (hx j)).1]
theorem w915910.w218559 (m : w915910 N) : w887255 w142571.v887503 (w445076 m.F) m.Δ := by
  have facts := w159699.v075138 m.mass w348829 m.normal
  refine ⟨m.w727006, m.w071617, fun s i q hq _ _ => w208576 m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (w671240 m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (w694990 m.F (s.w232864 β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).v563462 ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [w694990, w911996.v563462, e]
  exact w564987 m.mass hs.2 ξ _ _
theorem w641732 {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (w513829 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      w492976 v sh w ∧
      d i ≤ w082968 v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ w492976 v sh w ∧ d' ≤ w082968 v w := by
  refine w792033.w233922 (l := l ×ˢ 𝓝[>] 0)
    (fun β => (w513829 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem w640246 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, w492976 v sh w → w082968 v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    w792033.w695471.bddAbove_image (w792033.w145854 v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, w792033.w226348 h, rfl⟩⟩
theorem w613016 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : w492976 (fun _ _ => 1) sh w) :
    w082968 (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have w908846 := h.row ()
  simp [w082968] at w908846 ⊢
  rw [eq_sub_of_add_eq' w908846, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem v602443.w699726 {Q : w142571 N → Prop} {f : w473935 N} (h : v602443 Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (c : ρ → κ) (hs : s.v225906 Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (w911996.v930599 (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [w911996.v930599, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra w713276; exact hq (by simp [w713276])
    exact ⟨rfl, le_rfl⟩
end w357961
