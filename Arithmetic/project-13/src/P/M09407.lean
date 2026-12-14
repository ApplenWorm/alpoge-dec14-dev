module

public import P.M38429

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w993984
open w142571 w903466

variable {N : Type} [w855532 N] [DecidableEq N] (m : w915910 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : w911996 N ρ κ}

theorem w683213 (hs : s.v225906 w142571.v887503) (on : s.w662836 I) (η : ℝ≥0) :
    w445076 m.F (up η I s) ≤ w445076 m.F s := by
  have mean := (m.rep.w499633 w348829 m.w218559 (w687185 (I := I) le_rfl)).1
  have w517091 := w795463 m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [w903466.v720974, w305512, ← fun i => m.w022636 (hs.1 i) (on i)] at w517091
  rwa [w694990, w694990]

structure w855058 (w150348 : ℝ) (I : Finset N) {κ : Type} (x : κ → w142571 N) : Prop where
  nonneg : 0 ≤ w150348
  on : ∀ i, (x i).w892331 I
  chain : ∀ ϱ, w150348 ≤ ϱ → ∀ i, ((x i).lift ϱ I).v887503

theorem w154597 {κ : Type} [Finite κ] {x : κ → w142571 N} (on : ∀ i, (x i).w892331 I) : ∃ w150348, w855058 w150348 I x :=
  let ⟨w150348, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).w284666))
  ⟨w150348, (h w150348 le_rfl).1, on, fun ϱ w041845 => (h ϱ w041845).2⟩

theorem w224142 {w150348 : ℝ} (h : w855058 w150348 I s.x) (w573381 : w803745 s.v) :
    AntitoneOn (fun ϱ => w445076 m.F (up ϱ I s)) (Set.Ici w150348) := fun ϱ w041845 σ _ le => by
  have w517091 := w683213 m (s := up ϱ I s) ⟨h.chain ϱ w041845, w573381⟩ (fun i => (h.on i).lift (h.nonneg.trans w041845))
    (σ - ϱ).toNNReal
  simpa only [w911996.w809305, fun i => (h.on i).v737122, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using w517091

variable {m} {f : w473935 N}

theorem w679839 (hf : v354363 w142571.v887503 (w445076 m.F) f) {w150348 : ℝ} (h : w855058 w150348 I s.x) (w573381 : w803745 s.v) :
    ∃ a b, ∀ ϱ, w150348 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id w573381
  refine ⟨∑ j, s.β (c j), w445076 m.F (up w150348 I s), fun ϱ w041845 => ?_⟩
  have valid : (up ϱ I s).v225906 w142571.v887503 := ⟨h.chain ϱ w041845, w573381⟩
  exact ⟨hf.w727006.w699726 _ c valid hc,
    (hf.le _ valid).trans (w224142 m h w573381 Set.self_mem_Ici w041845 w041845)⟩

theorem w537292 (m : w915910 N) : w843786 atTop (w445076 m.F) (w861497 atTop (w445076 m.F)) := by
  refine w373476 le_rfl m.w218559.w727006 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨w150348, h⟩ := w154597 on
  obtain ⟨a, b, w483221⟩ := w679839 m.w218559.v586620 h hs.2
  have anti : Antitone fun ϱ => w445076 m.F (up (max ϱ w150348) I s) := fun ϱ σ le =>
    w224142 m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (w483221 _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop w150348] with ϱ w041845
    rw [max_eq_left w041845]

theorem w131502 (hf : v354363 w142571.v887503 (w445076 m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    w843786 𝒰 f (w861497 𝒰 f) := by
  refine w373476 h𝒰 hf.w727006 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨w150348, h⟩ := w154597 on
  obtain ⟨a, b, w483221⟩ := w679839 hf h hs.2
  exact ⟨_, w329950 𝒰 (h𝒰 ((eventually_ge_atTop w150348).mono fun ϱ w041845 =>
    abs_le_max_abs_abs (w483221 ϱ w041845).1 (w483221 ϱ w041845).2))⟩

namespace w843786
variable {J J' : w473935 N} {Δ : ℕ → w473935 N} (lim : w843786 atTop J J') (h : w887255 w142571.v887503 J Δ)
include lim h

theorem v563462 {ξ : ℝ} (hξ : 0 < ξ) (hs : s.v225906 v818032) : J' (s.v563462 ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := w086469 hs
  have w278090 := (lim.tendsto (s := s.v563462 ξ) ⟨fun i => w982588.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).v563462 hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (w278090.congr' ((w306931 hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, w911996.v563462, w911996.w809305, w172223 hξ]

theorem v242335 (hs : s.v225906 v818032) : ConvexOn ℝ Set.univ fun β => J' (s.w232864 β) := by
  obtain ⟨I, on⟩ := w086469 hs
  have w156992 := fun β => lim.tendsto (s := s.w232864 β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (w156992 _) (((w156992 β).const_smul a).add ((w156992 β').const_smul b))
    ((w306931 hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem v908891 {x x' : w142571 N} (hc : w882850 I x x') (ϑ : ℝ) :
    J' (w911996.v908891 x x' ϑ) = ϑ + w480239 (w368385 I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (w962907 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (w981716 hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.w284666, hc.2.1.w284666, eventually_ge_atTop 0] with ϱ ch ch' w041845
  rw [w346631, h.pair I _ _ ϑ ch ch' (hc.lift w041845).1, (hc.lift w041845).2]
end w843786

theorem w793317 (m : w915910 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    w887255 v818032 (w861497 atTop (w445076 m.F)) fun ℓ => w861497 𝒰 (m.Δ ℓ) :=
  have lim := w537292 m
  have w180598 : w843786 𝒰 (w445076 m.F) (w861497 atTop (w445076 m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { w727006 := lim.w727006 le_rfl m.w218559.w727006
    w071617 := w180598.w071617 h𝒰 m.w071617 fun _ hℓ => w131502 (m.w218559.w025881 hℓ) h𝒰
    unit := fun _ i q hq => lim.w680292 le_rfl fun s => m.w218559.unit s i q hq
    scale := fun _ _ hξ hs => lim.v563462 m.w218559 hξ hs
    convex := fun _ hs => lim.v242335 m.w218559 hs
    pair := fun _ _ _ ϑ _ _ hc => lim.v908891 m.w218559 hc ϑ }

end w357961.w993984
