module

public import P.M82827
public import P.M19270
public import P.M37047
public import P.M00624
import P.M39428

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem v412880.w712004 {P : Type} (G : v412880 P) (ι : v297605 → P) (H : Set v297605) (hH : Convex ℝ H) (c : v297605) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.w735106 ∧ (∀ O, G.v974137 O → F.v974137 O) ∧
      ∀ x : w048932 v297605, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  w046433.w176180 G hH hc hι

private theorem w396593 {f : v297605 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : v297605) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact v412880.ext h

theorem v851777 (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → v297605 => F.val (w156992 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr w870350 => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq w870350
  refine F.v964276 T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.w749239, F.w749239, F.w749239, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem v414582 (x : w048932 v297605) (c : v297605) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : v297605 => F.val (w156992 x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr w870350 => by
      have h := (F.v851777 x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr w870350
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq w870350
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : v297605, F.val (w156992 x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.v818434 := fun c =>
    F.w273074 (x := w156992 x.T fun v => x.y v + c) x.w099673 c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.w749239, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (w396593 hconv hbdd c 0) (w396593 hconv hbdd 0 c)

theorem v959279 (x : w048932 v297605) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem v026914 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := v412880.w326539 𝒰 (fun G : Flat => G.tov412880) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.w749239 p q).le⟩
  have w511228 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (v412880.w229311 hF p q) (tendsto_const_nhds.congr fun G => (G.w749239 p q).symm)
  refine ⟨⟨F, w511228⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := v026914

theorem w424372 (f : v297605 → v297605) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : w048932 v297605, c * G.val x = (F.v663963 f).val x) ∧ ∀ O, F.v974137 O → G.v974137 O :=
  ⟨⟨(F.v663963 f).v563462 c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [v412880.w622924, v412880.w153851, F.w749239, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => v412880.v974137.v563462 (v412880.v974137.v663963 hO f) _ (inv_nonneg.2 hc.le)⟩

theorem v951689 : ∃ G : Flat, G.w735106 ∧ G.w098372 F.tov412880 ∧ ∀ O, F.v974137 O → G.v974137 O := by
  obtain ⟨G, h1, h2, h3⟩ := F.tov412880.w712004 id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.w749239 p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem w065526 (O : w724855) : IsClosed {F : Flat | F.v974137 O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 w404670 H => ?_
  have hsub : {G : Flat | G.v974137 O} ⊆ {G | G.val (w156992 S y) ≤ G.val (w156992 T y)} := fun G hG => hG S T y hS hT hS0 w404670 H
  exact closure_minimal hsub (isClosed_le (Flat.v959279 _) (Flat.v959279 _)) hF

theorem w197024 : IsClosed {F : Flat | F.w735106} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.w735106} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.v959279 _) ((Flat.v959279 x).const_mul t)) hF

private theorem w829494 (F : Flat) : IsClosed {G : Flat | G.w098372 F.tov412880} := by
  simp only [v412880.w098372, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.v959279 x) continuous_const

theorem w389242 {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.w098372 F.tov412880 → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have w005232 : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.w098372 G.1.tov412880}) := fun G => hK.inter (w829494 _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.w098372 G.1.tov412880})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (w005232 G).isCompact) w005232
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG w927910 => Flat.ext (funext fun x => le_antisymm (w927910 x) (hF.2 hG w927910 x))⟩

private theorem w392974 {F G : Flat} (hF : F.w735106) (hG : G.w735106)
    (h : ∀ l : w048932 v297605, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.w098372 F.tov412880 := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem w039973.w883009 (C : w039973) (x : w048932 v297605) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (w048932 v297605)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (w048932 v297605) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have w005232 : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.v959279 l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have w373821 : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.v959279 x) continuous_const)
  obtain ⟨i, hi⟩ := w373821.isCompact.elim_directed_family_closed t w005232 (Set.disjoint_left.2 fun G hG w112793 => by
    obtain rfl := C.minimal G hG.1 (w392974 (C.w475112 _ C.mem) (C.w475112 G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 w112793 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end w357961
