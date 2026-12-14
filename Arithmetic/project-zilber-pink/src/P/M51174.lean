module

public import P.M82827
public import P.M19270
public import P.M37047
public import P.M00624
import P.M39428

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem v412880.w712004 {P : Type} (G : v412880 P) (ι : v297605 → P) (H : Set v297605) (hH : Convex ℝ H) (c : v297605)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.w735106 ∧ (∀ O, G.v974137 O → F.v974137 O) ∧
      ∀ x : w048932 v297605, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact w046433.w176180 G hH hc hι

private theorem w396593 {f : v297605 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : v297605) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have w167635 : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [w167635, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem v851777 (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → v297605 => F.val (w156992 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.tov412880.v964276 T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.w749239, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem v414582 (x : w048932 v297605) (c : v297605) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : v297605 → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.v851777 x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.v818434 := fun c =>
    F.w273074 (x := { x with y := fun v => x.y v + c }) x.w099673 c (by positivity) fun v => by
      rw [F.w749239, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((w396593 hφ hB c 0).antisymm (w396593 hφ hB 0 c)).trans h0

theorem v959279 (x : w048932 v297605) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem v026914 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := v412880.w326539 𝒰 (fun G : Flat => G.tov412880) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.w749239 p q).le⟩
  have w511228 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (v412880.w229311 hlim p q)
      (tendsto_const_nhds.congr fun G => (G.w749239 p q).symm)
  refine ⟨⟨F, w511228⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := v026914

theorem w424372 (f : v297605 → v297605) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : w048932 v297605, c * G.val x = (F.v663963 f).val x) ∧ ∀ O, F.v974137 O → G.v974137 O := by
  refine ⟨⟨(F.v663963 f).v563462 c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => v412880.v974137.v563462 (h.v663963 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [v412880.w622924, v412880.w153851, F.w749239, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem v951689 : ∃ G : Flat, G.w735106 ∧ G.w098372 F.tov412880 ∧ ∀ O, F.v974137 O → G.v974137 O := by
  obtain ⟨G, hG, w245098, hle⟩ := v412880.w712004 F.tov412880 id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.w749239 p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, w245098⟩

end Flat

theorem w065526 (O : w724855) : IsClosed {F : Flat | F.v974137 O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 w404670 h
  exact closure_minimal (t := {G : Flat | G.val (w156992 S y) ≤ G.val (w156992 T y)})
    (fun G (hG : G.v974137 O) => hG S T y hS hT hS0 w404670 h)
    (isClosed_le (Flat.v959279 _) (Flat.v959279 _)) hF

theorem w197024 : IsClosed {F : Flat | F.w735106} := by
  simp only [Flat.w735106, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.v959279 _) (continuous_const.mul (Flat.v959279 x))

private theorem w829494 (F : Flat) : IsClosed {G : Flat | G.w098372 F.tov412880} := by
  simp only [v412880.w098372, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.v959279 x) continuous_const

theorem w389242 {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.w098372 F.tov412880 → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c w982931 hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.w098372 z.tov412880})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, w982931 z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (w829494 _)).isCompact)
      fun z => hK.inter (w829494 _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG w927910 => Flat.ext (funext fun x => (w927910 x).antisymm (hF.2 hG w927910 x))⟩

private theorem w392974 {F G : Flat} (hF : F.w735106) (hG : G.w735106)
    (h : ∀ l : w048932 v297605, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.w098372 F.tov412880 := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem w039973.w883009 (C : w039973) (x : w048932 v297605) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (w048932 v297605)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have w512847 : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.v959279 x) continuous_const)
  let I := {p : List (w048932 v297605) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := w512847.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.v959279 l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, w860779⟩ w264725 => by
      have w848406 : G.val x ≤ C.F.val x - ε := w860779
      rw [Set.mem_iInter] at w264725
      rw [C.minimal G hG (w392974 (C.w475112 _ C.mem) (C.w475112 _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          w264725 ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at w848406
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end w357961
