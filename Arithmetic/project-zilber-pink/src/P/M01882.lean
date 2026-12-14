import Mathlib
import P.M64212
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w914194 : w170018 := by
  intro c1 w712515 w393428 w892391 w747348 w583709 w615340 w744023 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, w557112, w313712, w289976, w363338⟩ := w892391 g m d1 d2 U v1 C α ρ a X
  have w911673 := w393428 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨w780697, hu2, hsum, w148330, hmem⟩ := w747348 (d1 ⊕ d2) (w768082 g) X.c a X.Δ X.D X.w754461 han w557112 w313712 w289976
  have hw0 : a w780697 ∈ X.D := X.w754461.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a w780697), w ∈ X.D := X.w754461.w575932.mem_nhds hw0
  have w757326 := w583709 (d1 ⊕ d2) (w768082 g) X.c X.D _ X.w754461.w575932 X.w754461.conv han w557112 hmem ⟨a w780697, hw0, w313712 w780697 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → v996760 g (w768082 g × w768082 g) := fun w => (X.s w, fun e => X.w656176 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.w548328 w hw).prod (analyticAt_pi_iff.2 fun e => X.w779332 e.1 e.2 w hw)
  have w050337 : ∀ w ∈ X.D, w897359 U X.Q w (σ w) := fun w hw =>
    ⟨(X.w228561 w hw).1, C.sub (X.w086263 w hw).1, fun j => by
      have := (X.w228561 w hw).2 j
      rw [← (w911673 w hw).1] at this
      exact this⟩
  have w800729 : ∀ w ∈ X.D, (w, σ w) ∈ w364208 U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.w754461.w575932.mem_nhds hw) w050337⟩
  obtain ⟨Γ, hΓ, hcov⟩ := w712515 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a w780697, σ (a w780697)) (w800729 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (w364208 U X.Q) (a w780697, σ (a w780697)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.w754461.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a w780697, σ (a w780697))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact w800729 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have w976298 : ∀ p ∈ connectedComponentIn (w364208 U X.Q) (a w780697, σ (a w780697)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (w800729 _ hw0)
  have hg0 : w906474 ℂ X.w656176 {a w780697} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.w779332 i j _ hw0
  have w573381 : ∀ i : d2, ev (sym (α w780697)) (v407895 X.c (.inr i) (a w780697)) = 0 := fun i => by
    have hz := (w911673 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [w363338 _ hw0 _ hz.2, ← (X.val w780697 hu2).1]
    exact w615340 g _ X.w656176 X.σ _ _ hg0 (X.w484214 _ hw0) (hD.mono fun w hw => (w911673 w hw).2.1) (X.w086263 _ hw0).2.1 hz.1
  obtain ⟨E, hE, w000881⟩ := w744023 g d1 d2 (sym (α w780697)) (fun i => v407895 X.c i (a w780697))
    (fun i => deriv (fun t => a t i) w780697) w573381 hsum (X.w754151 w780697 hu2)
  refine ⟨w780697, hu2, _, Γ, _, E, hΓ, hcov, hconn, w976298, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, w148330, ?_, hE, w000881⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.w656176 (a w780697) hcov hconn.isPreconnected hΓ w976298 (X.w548328 _ hw0).continuousAt hg0
    (by rw [X.w479701 w780697 hu2]; exact (X.val w780697 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.w086263 w hw).1, w757326 w hw⟩)

def w949109.w279111 {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g))
    (h : ∀ p ∈ S, p.2.1 ∈ w624951 g) : w949109 S Γ g where
  pr := id
  π := Γ.subtype
  w464246 := fun p hp => ⟨analyticAt_id, h p hp⟩
  w163620 := fun _ _ _ => rfl

theorem w136627 : w178010 := by
  intro w630743 core mon w350338 w896944 a3 w815693 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨w780697, hu2, S, Γ, 𝔥, E, -, hcov, hconn, w976298, hgr, -, w148330, w248070, hE, w000881⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (w949109.w279111 S Γ fun p hp => hU (w976298 p hp))
  have w660186 : ∀ u ∈ X.Δ, α u ∈ (fun p : w052118 g (d1 ⊕ d2) (w768082 g × w768082 g) =>
      (w949109.w279111 S Γ fun p hp => hU (w976298 p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.w754461.maps hu)).1, X.w479701 u hu⟩
  have hH : sym (α w780697) ∈ w499241 g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨w780697, X.sub hu2, 𝔫, hn.sp, hn.normal _ (w660186 _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.w754461.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (w660186 u hu) _ (w660186 _ hu2)
  · have hr : (w949109.w279111 S Γ fun p hp => hU (w976298 p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (v460876 g ℚ)) w148330
      (fun γ hγ b hb => w248070 γ hγ 𝔥 b w148330 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((w350338 g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (w990159 (α w780697)) _ (w630743 g _ hH).2.1 ((w896944 g 𝔫).2 hn.sp) (w896944 g 𝔫).1 (hn.normal _ (w660186 _ hu2))
    have h4 := w815693 g _ hH (w600514 (𝔫 : Set (v460876 g ℚ)) ⊓ pp (w990159 (α w780697))) E inf_le_right
      (fun c hc => w000881 _ (h2 c (h3 hc)))
    omega

theorem w898644 : w454248 := by
  intro w896944 w888237 w345313 w953975 w823203 w748634 g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := w888237 g m U α C hα hnc
  obtain ⟨R⟩ := w345313 g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := w953975 g m s t U _ C α ρ a hP R
  obtain ⟨w780697, hu2, 𝔫, w217862, w504272, w000881, hdim⟩ := w748634 g m s t U _ C α ρ a hU hP X
  have h := w823203 g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.w408794 (fun u hu => hU (C.sub (hP.mem hu)))
    w780697 hu2 w504272 (w896944 g 𝔫).1 w000881
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, w217862, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem w521487 : w207249 := by
  intro w630743 w030712 w353047 w836210 w477311 w350338 g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : w052118 g d e => X.pr p.2.1) '' S with hT
  let A : Set (v460876 g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (w990159 v - w990159 v').map l}
  obtain ⟨⟨L, hL⟩, w855606⟩ := w350338 g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (v460876 g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(w477311 g' X.π.range _ l).2 ?_, (w477311 g' X.π.range _ l).1 (w353047 g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : w522554 (w990159 (X.pr q.2.1)) := (w630743 g' _ (X.w464246 q hq).2).2.1.2.1
    have h2 : w522554 (w990159 (X.pr q'.2.1)) := (w630743 g' _ (X.w464246 q' hq').2).2.1.2.1
    unfold w522554 at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      w990159 v - w990159 v' ∈ w600514 (LieSubalgebra.lieSpan ℚ (v460876 g' ℚ) A : Set (v460876 g' ℚ)) := fun v w573381 v' hv' =>
    (w836210 g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, w573381, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (v460876 g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, w573381, v', hv', l, rfl⟩
    have := (w836210 g' _ _).1 (hm v w573381 v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (w855606 c ((hL c).1 (hle hc)).2).1
      have := hk (w990159 (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((w030712 g').2.2 _).2 _ (X.w464246 q hq).2, ← X.w163620 δ q hq]
      exact hdiff _ ⟨_, hcov.w050415 δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end w810138.w468798
