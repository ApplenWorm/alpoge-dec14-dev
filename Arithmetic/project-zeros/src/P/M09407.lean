module
public import P.M38429

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w993984
open w142571 w903466

variable {N : Type} [w855532 N] [DecidableEq N] (m : w915910 N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : w911996 N ρ κ}

theorem w683213 (hs : s.v225906 w142571.v887503) (on : s.w662836 I) (η : ℝ≥0) :
    w445076 m.F (up η I s) ≤ w445076 m.F s := by
  rw [w694990, w694990]
  simp only [up, w911996.w809305, fun i => m.w022636 (hs.1 i) (on i) η]
  refine (w237225 m.mass hs.2 _ _ _).trans_eq ?_
  simp [w560912.w064075, (m.rep.w499633 w348829 m.w218559 (w687185 (I := I) le_rfl)).1]

structure w855058 (w150348 : ℝ) (I : Finset N) {κ : Type} (x : κ → w142571 N) : Prop where
  nonneg : 0 ≤ w150348
  on : ∀ i, (x i).w892331 I
  chain : ∀ ϱ, w150348 ≤ ϱ → ∀ i, ((x i).lift ϱ I).v887503

theorem w154597 {κ : Type} [Finite κ] {x : κ → w142571 N} (on : ∀ i, (x i).w892331 I) :
    ∃ w150348, w855058 w150348 I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).w284666)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ w041845 => ha ϱ ((le_max_left _ _).trans w041845)⟩

theorem w224142 {w150348 : ℝ} (h : w855058 w150348 I s.x) (w573381 : w803745 s.v) :
    AntitoneOn (fun ϱ => w445076 m.F (up ϱ I s)) (Set.Ici w150348) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, w911996.w809305, (h.on _).v737122, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact w683213 m (s := up a I s) ⟨h.chain a ha, w573381⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : w473935 N}

theorem w679839 (hf : v354363 w142571.v887503 (w445076 m.F) f) {w150348 : ℝ} (h : w855058 w150348 I s.x)
    (w573381 : w803745 s.v) :
    ∃ a b, ∀ ϱ, w150348 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using w573381
  refine ⟨∑ j, s.β (c j), w445076 m.F (up w150348 I s), fun ϱ w041845 => ?_⟩
  have w107972 : (up ϱ I s).v225906 w142571.v887503 := ⟨h.chain ϱ w041845, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.w727006.w699726 _ c w107972 hc, (hf.le _ w107972).trans
    (w224142 m h (fun j => ⟨c j, hc j⟩) le_rfl w041845 w041845)⟩

theorem w537292 (m : w915910 N) :
    w843786 atTop (w445076 m.F) (w861497 atTop (w445076 m.F)) := by
  refine w373476 le_rfl m.w218559.w727006 fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨w150348, h⟩ := w154597 (I := I) on
  obtain ⟨a, _, hab⟩ := w679839 m.w218559.v586620 h hs.2
  let g := fun ϱ => w445076 m.F (up (max ϱ w150348) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => w224142 m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop w150348] with ϱ w041845
  simp [g, max_eq_left w041845]

theorem w131502 (hf : v354363 w142571.v887503 (w445076 m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    w843786 𝒰 f (w861497 𝒰 f) := by
  refine w373476 h𝒰 hf.w727006 fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨w150348, h⟩ := w154597 (I := I) on
  obtain ⟨a, b, hab⟩ := w679839 hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop w150348).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace w843786
variable {J J' : w473935 N} {Δ : ℕ → w473935 N} (lim : w843786 atTop J J')
  (h : w887255 w142571.v887503 J Δ)
include lim h

theorem v563462 {ξ : ℝ} (hξ : 0 < ξ) (hs : s.v225906 v818032) : J' (s.v563462 ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := w086469 hs
  have hs' : (s.v563462 ξ).v225906 v818032 := ⟨fun i => w982588.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.v563462 ξ) = (up ϱ I s).v563462 ξ := fun ϱ => by
    simp only [up, w911996.w809305, w911996.v563462, w172223 hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).v563462 hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [w306931 hs on] with ϱ w573381
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ w573381]

theorem v242335 (hs : s.v225906 v818032) : ConvexOn ℝ Set.univ fun β => J' (s.w232864 β) := by
  obtain ⟨I, on⟩ := w086469 hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.w232864 β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [w306931 hs on] with ϱ w573381
  exact (h.convex (up ϱ I s) w573381).2 trivial trivial ha hb hab

theorem v908891 {x x' : w142571 N} (hc : w882850 I x x') (ϑ : ℝ) :
    J' (w911996.v908891 x x' ϑ) = ϑ + w480239 (w368385 I x x') ϑ := by
  have t := lim.tendsto (w962907 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (w981716 hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.w284666, hc.2.1.w284666, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [w346631, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end w843786

theorem w793317 (m : w915910 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    w887255 v818032 (w861497 atTop (w445076 m.F)) fun ℓ => w861497 𝒰 (m.Δ ℓ) :=
  have lim := w537292 m
  { w727006 := lim.w727006 le_rfl m.w218559.w727006
    w071617 := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : w843786 𝒰 _ _).w071617 h𝒰 m.w071617
      fun _ hℓ => w131502 (m.w218559.w025881 hℓ) h𝒰
    unit := fun _ i q hq => lim.w680292 le_rfl fun t => m.w218559.unit t i q hq
    scale := fun _ _ => lim.v563462 m.w218559
    convex := fun _ => lim.v242335 m.w218559
    pair := fun _ _ _ ϑ _ _ hc => lim.v908891 m.w218559 hc ϑ }

end w357961.w993984
