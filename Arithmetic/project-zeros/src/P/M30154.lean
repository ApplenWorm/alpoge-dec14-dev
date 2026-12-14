module
public import P.M02596
import P.M36002
import P.M16148
import P.M60369
import P.M00392

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w722610
variable (P : w722610) (W : ℕ → w816265) (𝒰 : Ultrafilter ℕ)
theorem w706105 : ∃ J Δ, P.w981995 W 𝒰 J Δ :=
  ⟨fun s => w973788 𝒰 fun i => P.J (s.w809305 (W i).v644959), fun ℓ => fun s => w973788 𝒰 fun i => P.Δ ℓ (s.w809305 (W i).v644959),
    fun s hs => ⟨(P.w295440 P.model.v586620 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.w295440 (P.model.w025881 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem w934922 (W : w816265) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    w560912.w663959 (P.F (W.v644959 x)) (P.F (W.v644959 x')) = W.v008408 (w560912.w663959 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.w470771, W.w470771]
  exact P.w793837 (hI.v426630 Finset.subset_union_left) (hI'.v426630 Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem w283482 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).v225906 w142571.v818032 :=
  ⟨fun b => by cases b <;> simpa [w911996.v908891], fun _ => ⟨true, fun _ => by simp [w911996.v908891]⟩⟩

variable {W} in
private theorem w408342 (hW : w816265.w514595 W) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂w560912.w663959 (P.F ((W i).v644959 x)) (P.F ((W i).v644959 x'))) atTop
          (𝓝 (∫ z, f z ∂w010032 p q r)) := by
  set μ := w560912.w663959 (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨w560912.w317781 _ _, w560912.w039952 _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.w499633 w982588 P.model hx).1, w560912.v463997, ← w560912.w687610 _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have w066881 : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.w499633 w982588 P.model hx').1, w560912.v463997, ← w560912.w362420 (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have w399631 := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.w767279 μ h2 (Prod.ext ((fst_integral w399631).trans m1) ((snd_integral w399631).trans w066881))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := w560912.w317781 (P.F x) (P.F x')
    have f2 := w560912.w039952 (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [w560912.w375710, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.w934922 _ hx hx', w795232 p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (hl : P.w981995 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : w816265.w514595 W)
include hl h𝒰 hW

private theorem w981995.v908891 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    J (w911996.v908891 x x' ϑ) = ϑ + w480239 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.w408342 hW hx hx'
  have w609506 : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (w283482 hx hx' ϑ)).1
  simp only [w816265.w638790, P.rep.w845403 w982588 P.model ((W _).w767385 hx) ((W _).w767385 hx')] at t
  rw [← w318093 hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) w609506).mono_left h𝒰).const_add ϑ)

theorem w981995.w218559 : w887255 w142571.v818032 J Δ := by
  have w446294 : w843695 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨w446294.w727006 P.model.w727006, w446294.w071617 P.model.w071617 fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => w446294.eq hs' hs fun n => P.model.unit (s.w809305 (W n).v644959) i q hq
      ((W n).w104423 hs) ((W n).w104423 hs'),
    fun s ξ hξ hs => w446294.v563462 P.model s hξ hs, fun s hs => w446294.v242335 P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.v908891 h𝒰 hW hx hx', P.rep.w075569 w982588 P.model hx hx' hc]
variable {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)
include r

private theorem w981995.w103269 {ι : Type} [Fintype ι] (w : w756613 ℚ ({x : w142571 v642603 // x.v818032} × ℝ) ι) :
    Tendsto (fun i => w322504.w553964 (M := P.M) (w.eval (w647159 w142571.v818032 fun x => P.F ((W i).v644959 x)))) 𝒰
      (𝓝 (w322504.w553964 (M := M) (w.eval (w647159 w142571.v818032 F)))) :=
  r.w103269 w982588 (hl.w218559 h𝒰 hW) _ w142571.v818032 (fun _ h => h) w982588.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).v644959 x)) (fun i => by rw [(W i).w846534, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).w104423 hs)).symm) w

private theorem w981995.w468427 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ w560912.w663959 (F x) (F x') = w010032 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.w408342 hW hx hx'
  refine ⟨p, q, s, hd, w133072 (l := (𝒰 : Filter ℕ))
    (fun i => w560912.w663959 (P.F ((W i).v644959 x)) (P.F ((W i).v644959 x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [w560912.w076839]
  exact hl.w103269 h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem w981995.v930172 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.w468427 h𝒰 hW r hx hx'
  have := w560912.w375710 (F x) (F x')
  rw [e, w030556, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem w981995.v666667 (x x' : w142571 v642603) (hx : x.v818032) (hx' : x'.v818032) : ∃ p q r, ∀ a b,
    w322504.w553964 (M := M) ((F x).step a ⊓ (F x').step b) = w585380 p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.w468427 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (w560912.w076839 (F x) (F x') a b).symm.trans (by rw [e, w697792])⟩
theorem w981995.v227210 : w313321 w142571.v818032 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := w503846 hS
  obtain ⟨w', rfl, hw'⟩ := w503846 hT
  obtain ⟨v, w573381⟩ := w756613.w398461.{0} w w'
  have lim := hl.w103269 h𝒰 hW r v
  simp only [w573381] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).w436868 hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.w103269 h𝒰 hW r w).mul (hl.w103269 h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).w767385 hy, (W i).w744055 hyI, rfl⟩

private theorem w981995.w362796 {x : w142571 v642603} (hx : x.v818032) : w225675 (F x) = w225675 (P.F x) :=
  (r.w499633 w982588 (hl.w218559 h𝒰 hW) hx).2.trans (P.rep.w499633 w982588 P.model hx).2.symm

private theorem w981995.w966426 {y x x' : w142571 v642603} (hy : y.v818032) (hx : x.v818032) (hx' : x'.v818032)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : w142571 v642603} (hz : z.v818032) => hl.w362796 h𝒰 hW r hz
  have w262988 : ∀ {a b : w142571 v642603}, a.v818032 → b.v818032 → w530770 (F a) (F b) = w530770 (P.F a) (P.F b) := fun ha hb => by
    rw [w530770, w530770, n ha, n hb, hl.v930172 h𝒰 hW r ha hb]
  have nb : w225675 (F x ⊞₂ F x') ^ 2 = w225675 (P.F y) ^ 2 := by
    rw [w909958, h, w909958, n hx, n hx', w262988 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = w225675 (P.F x') := by rw [dist_comm, w809199]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = w225675 (P.F x) := by rw [w661912, dist_comm, w809199]
  refine w903466.w966426 ((n hy).trans ((sq_eq_sq₀ (w603083 _) (w603083 _)).1 nb).symm).le ?_
  rw [nb, w262988 hy hx, w262988 hy hx', h, w530770, w530770, e1, e2]
  linarith
theorem w981995.add (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.w966426 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem w981995.lift (ϱ : ℝ≥0) (I : Finset v642603) (x : w142571 v642603) (hx : x.w892331 I) :
    F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | w041845
  · rw [NNReal.coe_zero, hx.v038501, w903466.v720974, w305512]
  have hT : (w142571.F (w253013 I)).v818032 := ⟨I, w142571.w861120 le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.w414092 w982588 P.model hT w041845] at e
  rw [← r.w414092 w982588 (hl.w218559 h𝒰 hW) hT w041845]
  exact hl.w966426 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (w982588.scale hT (by positivity)) ⟨I, hx⟩ e
theorem w981995.w453896 (ϱ : ℝ≥0) (I : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.v930172 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.v930172 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.w453896 ϱ I x x' hx hx']
end w722610

end w357961
