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

private theorem w714546 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, w903466.v039638, dist_comm, mid, w525881 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace w722610
variable (P : w722610) (W : ℕ → w816265) (𝒰 : Ultrafilter ℕ)
theorem w706105 : ∃ J Δ, P.w981995 W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => w973788 𝒰 fun i => P.Δ ℓ (s.w809305 (W i).v644959), fun s hs =>
    ⟨(P.w295440 P.model.v586620 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.w295440 (P.model.w025881 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem w934922 (W : w816265) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    w560912.w663959 (P.F (W.v644959 x)) (P.F (W.v644959 x')) = W.v008408 (w560912.w663959 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.w470771, W.w470771, w816265.v008408]
  exact P.w793837 (I := I ∪ I') (hI.v426630 Finset.subset_union_left) (hI'.v426630 Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem w408342 (hW : w816265.w514595 W) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂w560912.w663959 (P.F ((W i).v644959 x)) (P.F ((W i).v644959 x'))) atTop
          (𝓝 (∫ z, f z ∂w010032 p q r)) := by
  have h2 : MemLp id 2 (w560912.w663959 (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨w560912.w317781 _ _, w560912.w039952 _ _⟩
  have h0 : ∫ z, z ∂w560912.w663959 (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.w499633 w982588 P.model hx).1]
    nth_rw 2 [(P.rep.w499633 w982588 P.model hx).1]
    rw [← (P.rep.w499633 w982588 P.model hx').1, w560912.w858248 _ (P.F x'), w560912.w734201 (P.F x),
      ← integral_pair (w560912.w811940 _ _) (w560912.w495244 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.w767279 _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (w560912.w317781 (P.F x) (P.F x')).integrable_sq
    have sq₂ := (w560912.w039952 (P.F x) (P.F x')).integrable_sq
    have w982834 := (w560912.w074202 (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub w982834
    rw [w560912.w375710]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ w982834, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.w934922 _ hx hx', w795232 p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (hl : P.w981995 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : w816265.w514595 W)
include hl h𝒰 hW

private theorem w981995.v908891 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    J (w911996.v908891 x x' ϑ) = ϑ + w480239 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.w408342 hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have w481695 := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [w318093 hd] at w481695
  have valid : (w911996.v908891 x x' ϑ).v225906 w142571.v818032 :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) w481695
  rw [(W i).w638790]
  exact P.rep.w845403 w982588 P.model ((W i).w767385 hx) ((W i).w767385 hx') ϑ

theorem w981995.w218559 : w887255 w142571.v818032 J Δ :=
  have lim : w843695 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { w727006 := lim.w727006 P.model.w727006
    w071617 := lim.w071617 P.model.w071617 fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).w104423 hs) ((W i).w104423 hs')
    scale := fun s _ hξ hs => lim.v563462 P.model s hξ hs
    convex := fun s hs => lim.v242335 P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.w075569 w982588 P.model hx hx' hc]
      exact hl.v908891 h𝒰 hW hx hx' ϑ }
variable {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)
include r

private theorem w981995.w103269 {ι : Type} [Fintype ι] (w : w756613 ℚ ({x : w142571 v642603 // x.v818032} × ℝ) ι) :
    Tendsto (fun i => w322504.w553964 (M := P.M) (w.eval (w647159 w142571.v818032 fun x => P.F ((W i).v644959 x)))) 𝒰
      (𝓝 (w322504.w553964 (M := M) (w.eval (w647159 w142571.v818032 F)))) := by
  refine r.w103269 w982588 (hl.w218559 h𝒰 hW) _ w142571.v818032 (fun _ h => h) w982588.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).w846534, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).w104423 hs), w694990, w694990]
  rfl

private theorem w981995.w468427 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ w560912.w663959 (F x) (F x') = w010032 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.w408342 hW hx hx'
  refine ⟨p, q, s, hd, w133072 (l := 𝒰)
    (fun i => w560912.w663959 (P.F ((W i).v644959 x)) (P.F ((W i).v644959 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [w560912.w076839]
    have word := hl.w103269 h𝒰 hW r ((w756613.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [w756613.eval, w647159] at word
    exact word
  · have w609506 : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf w609506).mono_left h𝒰

theorem w981995.v930172 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.w468427 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, w560912.w375710, law, w030556]
theorem w981995.v666667 (x x' : w142571 v642603) (hx : x.v818032) (hx' : x'.v818032) : ∃ p q r, ∀ a b,
    w322504.w553964 (M := M) ((F x).step a ⊓ (F x').step b) = w585380 p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.w468427 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← w697792, ← law, w560912.w076839]; rfl⟩
theorem w981995.v227210 : w313321 w142571.v818032 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := w503846 hS
  obtain ⟨w', rfl, w937026⟩ := w503846 hT
  obtain ⟨v, w573381⟩ := w.w398461 w'
  have step : ∀ i {A : Finset v642603} (x : w142571 v642603) (a : ℝ), x.v818032 → x.w892331 A →
      (P.F ((W i).v644959 x)).step a ∈ w127576 w142571.v818032 P.F ((W i).v114596 A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).w767385 hx, (W i).w744055 hA, rfl⟩
  have lim := hl.w103269 h𝒰 hW r v
  rw [w573381 M.tov747052] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.w103269 h𝒰 hW r w).mul (hl.w103269 h𝒰 hW r w'))
  rw [w573381 P.M.tov747052]
  exact P.prod _ _ ((W i).w436868 hd) _ _ (on _ _ _ (step i)) (w937026 _ _ _ (step i))

private theorem w981995.w966426 {y x x' : w142571 v642603} (hy : y.v818032) (hx : x.v818032) (hx' : x'.v818032)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : w142571 v642603}, z.v818032 → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.w414092 w982588 (hl.w218559 h𝒰 hW) hz two_ne_zero,
        ← P.rep.w414092 w982588 P.model hz two_ne_zero]
      exact hl.v930172 h𝒰 hW r hy (w982588.scale hz (by norm_num))
  refine w167761 ?_ ?_
  · rw [double hx, h, w714546, hl.v930172 h𝒰 hW r hx hx']
  · rw [double hx', h, w661912, w714546, hl.v930172 h𝒰 hW r hx hx', dist_comm]

theorem w981995.add (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.w966426 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem w981995.lift (ϱ : ℝ≥0) (I : Finset v642603) (x : w142571 v642603) (hx : x.w892331 I) :
    F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.v038501, w903466.v720974, w305512]
  have top : (w142571.F (w253013 I)).v818032 := ⟨I, w142571.w861120 le_rfl⟩
  rw [← r.w414092 w982588 (hl.w218559 h𝒰 hW) top ne]
  refine hl.w966426 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (w982588.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.w414092 w982588 P.model top ne, P.lift ϱ I x hx]
theorem w981995.w453896 (ϱ : ℝ≥0) (I : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.v930172 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.w453896 ϱ I x x' hx hx').trans (hl.v930172 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end w722610

end w357961
