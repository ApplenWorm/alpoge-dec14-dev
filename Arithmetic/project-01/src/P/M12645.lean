import Mathlib
import P.M37506
import P.M79220
import P.M93610
import P.M18285
import P.M03644
import P.M46485
import P.M29849
import P.M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w620821

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem w250746 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => w760293 θ (z i) (z k)) := by
  simp only [w760293, w108810, w676125, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem w425506 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => w389865 θ (z i) (z k)) (w449642 n) := by
  have hD : DifferentiableOn ℂ w988920 v017302 := w099071.J.w191729.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => w988920 (z i)) (w449642 n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => w988920 (z k)) (w449642 n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((w250746 θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem w967290 {n : ℕ} (X : v232698 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r))
    (hθ : ∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : w558414 n) (γ γ' : Fin n → SL(2, ℤ)) (hg : w767388 X.α0 (w040099 γ P))
    (hg' : w767388 X.α0 (w040099 γ' P)) {u : ℂ} (hu : u ∈ v017302) :
    w427552 θ i k (w040099 γ' P) u = w427552 θ i k (w040099 γ P) u := by
  have hcomp : ∀ v ∈ v017302, v089970 (γ' * γ⁻¹) (w040099 γ P v) = w040099 γ' P v := by
    intro v w573381
    rw [w556020.w483034 (γ' * γ⁻¹) γ P w573381, inv_mul_cancel_right]
  have w926297 : w767388 X.α0 (fun v => v089970 (γ' * γ⁻¹) (w040099 γ P v)) :=
    w556020.w015950 X.α0 hg' (fun v w573381 => (hcomp v w573381).symm)
  have hΓ : w975850 X.α0 (γ' * γ⁻¹) := w224972 n X.α0 (γ' * γ⁻¹) (w040099 γ P) hg w926297
  have w378989 := w873320 w663138 n X i hi k hk hik θ w751357 hθ (γ' * γ⁻¹) hΓ
  have w316117 := w673297 θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => w378989 p)
  have hz := w099071.I.w498153.w231901 γ P hu
  show w389865 θ (w040099 γ' P u i) (w040099 γ' P u k) = w389865 θ (w040099 γ P u i) (w040099 γ P u k)
  rw [← hcomp u hu]
  exact w316117 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem w913032 {n : ℕ} (X : v232698 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r))
    (hθ : ∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : w558414 n) (γ : Fin n → SL(2, ℤ)) (hg : w767388 X.α0 (w040099 γ P)) {u : ℂ} (hu : u ∈ v017302) :
    w427552 θ i k (w040099 γ P) (u + 1) = w427552 θ i k (w040099 γ P) u := by
  have hg1 := w527811 n X.α0 γ P hg
  rw [← w967290 X hi hk hik θ w751357 hθ P γ _ hg hg1 hu]
  simp only [w427552, w099071.I.w498153.w456877]

def w839332 {n : ℕ} (α0 : w558414 n) (𝓑 : Set (w558414 n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ v017302 ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), w767388 α0 (w040099 γ' β) ∧
    ∃ u' ∈ R, α u = w040099 γ' β u'}

theorem w330233 (c : ℂ) : {w | w ∈ v017302 ∧ w478872 w = c}.Countable := by
  by_cases h : {w | w ∈ v017302 ∧ w478872 w = c}.Nonempty
  · obtain ⟨w579066, hw0, hj0⟩ := h
    have := w099071.I.w179731.w622858
    refine (Set.countable_range fun g : SL(2, ℤ) => w091073 g w579066).mono ?_
    rintro w ⟨hw, hj⟩
    have w610183 : w796585 (⟨w579066, hw0⟩ : UpperHalfPlane) = w796585 ⟨w, hw⟩ := by
      rw [← w018188, ← w018188]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := w099071.J.w851056 _ _ w610183
    refine ⟨g, ?_⟩
    show w091073 g ((⟨w579066, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [w099071.I.w523531, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem v153612 {n : ℕ} (C : w569116 n) (𝓑 : Set (w558414 n)) (w105420 : Set (Fin n → ℂ))
    (hcov : C.V ⊆ w105420 ∪ ⋃ β ∈ 𝓑, w289926 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : w558414 n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ v017302) (hW : w040099 γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ v017302) ∧ w289926 z ∈ w105420}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, w040099 γ P u = w040099 γ' β u' := by
  have hz : ∀ j, w040099 γ P u j ∈ v017302 := Set.mem_univ_pi.1 (w099071.I.w498153.w231901 γ P hu)
  have hV : w289926 (w040099 γ P u) ∈ C.V := by
    have e : w289926 (w040099 γ P u) = w289926 (P.β u) :=
      w099071.P.w171634.w732839 w099071.J.w191729 γ (fun j => w099071.P.w171634.w857373 P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : w289926 (w040099 γ P u) ∉ w105420 := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', w421634, rfl⟩, hx⟩ := h
    have w721131 : ∀ j, ∃ g : SL(2, ℤ), w040099 γ P u j = w091073 g (β.β u' j) := by
      intro j
      have hb := w099071.P.w171634.w857373 β (w788328 w421634) j
      have w610183 : w796585 (⟨β.β u' j, hb⟩ : UpperHalfPlane) = w796585 ⟨w040099 γ P u j, hz j⟩ := by
        rw [← w018188, ← w018188]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := w099071.J.w851056 _ _ w610183
      refine ⟨g, ?_⟩
      show w040099 γ P u j = w091073 g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [w099071.I.w523531, ← hg]
    choose γ' hγ' using w721131
    exact ⟨β, hβ, γ', u', w421634, funext hγ'⟩

theorem w026956 {n : ℕ} (X : v232698 n) (𝓑 : Set (w558414 n)) (w667559 : 𝓑.Finite)
    (w330382 : ∀ β ∈ 𝓑, Over β X.C) (w105420 : Set (Fin n → ℂ)) (hV0 : w105420.Finite)
    (hcov : X.C.V ⊆ w105420 ∪ ⋃ β ∈ 𝓑, w289926 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : w558414 n)
    (hP : Over P X.C) (hg : w767388 X.α0 (w040099 γ P)) : (w839332 X.α0 𝓑 (w040099 γ P)).Countable := by
  classical
  have := w099071.I.w179731.w622858
  have : Countable 𝓑 := w667559.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ v017302) ∧ w289926 z ∈ w105420} with w591657
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => w330233 (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨w289926 z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (w040099 γ P) (fun p => w040099 p.1 p.2.1)
  have hA : ∀ m, w650034 X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, w330382 _ p.2.2, rfl⟩
  let w213904 : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    w040099 γ P u = w040099 p.1 p.2.1 v
  have w169809 : ∀ u ∈ v017302, w040099 γ P u ∉ W → w213904 u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', w421634, he⟩ := v153612 X.C 𝓑 w105420 hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', w421634, he⟩
  let pick : ℂ → ι := fun u => if h : w213904 u then some (Classical.choose h) else none
  have w197876 : ∀ u, (h : w213904 u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have w816570 : ∀ u ∈ v017302, w040099 γ P u ∉ W → ∃ v ∈ v017302, A (pick u) v = w040099 γ P u := by
    intro u hu hW'
    have h := w169809 u hu hW'
    obtain ⟨v, w910205, w573381⟩ := Classical.choose_spec h
    refine ⟨v, w788328 w910205, ?_⟩
    rw [w197876 u h]
    exact w573381.symm
  have hS : X.C.S.Nonempty := X.w532411.mono X.w933410
  have hc := w719572 n X.C X.α0 (w040099 γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W v017302 pick hW
    subset_rfl w816570
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', w926297⟩ := hcon
  have h := w169809 u hu hW'
  obtain ⟨v, w910205, w573381⟩ := Classical.choose_spec h
  rw [w197876 u h] at w926297
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, w926297,
    v, w910205, w573381⟩


theorem w129540 (hC : w534779) : w099071.I.w176746 := by
  intro n X i hi k hk hik θ w751357 hθ
  classical
  have hS : X.C.S.Nonempty := X.w532411.mono X.w933410
  obtain ⟨𝓑, w941741, w330382, w105420, hV0, hcov⟩ := w099071.P.w413152 n X.C hS
  set G : Set (w558414 n) := {β | β ∈ 𝓑 ∧ ∃ γ, w767388 X.α0 (w040099 γ β)} with w281082
  have hGf : G.Finite := w941741.subset fun β h => h.1
  let w142515 : w558414 n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, w767388 X.α0 (w040099 γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, w767388 X.α0 (w040099 (w142515 β) β) := by
    intro β hβ
    simp only [w142515, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have w631707 : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ v017302, g (w221971 u) = w427552 θ i k (w040099 (w142515 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := w644729 θ i k (w142515 β) β
    exact hC _ K (w099071.I.w498153.w140114 ⟨_, β, w330382 β hβ.1, rfl⟩ (w425506 θ i k))
      (fun u hu => w913032 X hi hk hik θ w751357 hθ β (w142515 β) (hγs β hβ) hu) hK
  choose! g hgd w112245 using w631707
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq w765190 using hmax
  have w069535 : ¬ v017302.Countable :=
    w099071.I.w179731.w655291 w099071.I.w179731.w098244 ⟨Complex.I, by simp [v017302]⟩
  have w347513 : w767388 X.α0 (w040099 1 X.α0) := by rw [w242948]; exact w558061 X.α0
  have w748697 : G.Nonempty := by
    have hc := w026956 X 𝓑 w941741 w330382 w105420 hV0 hcov 1 X.α0 X.w257393 w347513
    have hns : ¬ v017302 ⊆ w839332 X.α0 𝓑 (w040099 1 X.α0) := fun h => w069535 (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, w108786⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), w767388 X.α0 (w040099 γ' β) ∧
        ∃ u' ∈ R, w040099 1 X.α0 u = w040099 γ' β u' := by
      by_contra hcon
      exact w108786 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨w704652, w195375, w657515⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf w748697
  set M : ℝ := ‖g w704652 (q w704652)‖ with hM
  have w019518 : ∀ β ∈ G, ∀ u' ∈ R, ‖w427552 θ i k (w040099 (w142515 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← w112245 β hβ u' (w788328 hu')]
    have hq' : w221971 u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, w682405, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (w765190 β hβ hq').trans (w657515 β hβ)
  have w735529 : ∀ (γ : Fin n → SL(2, ℤ)) (P : w558414 n), ∀ u ∈ v017302,
      u ∉ w839332 X.α0 𝓑 (w040099 γ P) → ‖w427552 θ i k (w040099 γ P) u‖ ≤ M := by
    intro γ P u hu w108786
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), w767388 X.α0 (w040099 γ' β) ∧
        ∃ u' ∈ R, w040099 γ P u = w040099 γ' β u' := by
      by_contra hcon
      exact w108786 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', w421634, he⟩ := this
    have w465659 : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : w427552 θ i k (w040099 γ P) u = w427552 θ i k (w040099 γ' β) u' := by
      simp only [w427552, he]
    rw [e1, w967290 X hi hk hik θ w751357 hθ β (w142515 β) γ' (hγs β w465659) hg' (w788328 w421634)]
    exact w019518 β w465659 u' w421634
  have w373821 := w026956 X 𝓑 w941741 w330382 w105420 hV0 hcov (w142515 w704652) w704652 (w330382 w704652 w195375.1) (hγs w704652 w195375)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g w704652 q0‖ ≤ M := by
    intro q0 w190203
    by_contra hlt
    push Not at hlt
    have w407423 : ({0} ∪ w221971 '' w839332 X.α0 𝓑 (w040099 (w142515 w704652) w704652) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (w373821.image w221971)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g w704652) ⁻¹' Set.Ioi M) :=
      (hgd w704652 w195375).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨w105579, ⟨w999942, w492061⟩, w359659⟩ :=
      (w407423.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, w190203, hlt⟩
    have w121752 : w105579 ≠ 0 := fun h => w359659 (Or.inl h)
    set w780697 := Function.Periodic.invQParam 1 w105579 with w635716
    have he : w221971 w780697 = w105579 := by
      rw [w048903]
      exact Function.Periodic.qParam_right_inv one_ne_zero w121752
    have hu2 : w780697 ∈ v017302 := by
      show 0 < w780697.im
      rw [w635716, Function.Periodic.im_invQParam]
      have h1 : ‖w105579‖ < 1 := by simpa [mem_ball, dist_zero_right] using w999942
      have h2 : 0 < ‖w105579‖ := norm_pos_iff.2 w121752
      have h3 : Real.log ‖w105579‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have w689838 : w780697 ∉ w839332 X.α0 𝓑 (w040099 (w142515 w704652) w704652) := fun h => w359659 (Or.inr ⟨w780697, h, he⟩)
    have hb := w735529 (w142515 w704652) w704652 w780697 hu2 w689838
    rw [← w112245 w704652 w195375 w780697 hu2, he] at hb
    exact absurd w492061 (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd w704652 w195375) (closedBall_subset_ball hr1 (hq w704652 w195375)) (fun q hq => hball q hq)
  set κ : ℂ := g w704652 (q w704652) with hκ
  have w426660 : ∀ u ∈ v017302, w427552 θ i k (w040099 (w142515 w704652) w704652) u = κ := by
    intro u hu
    rw [← w112245 w704652 w195375 u hu]
    exact hconst (w099071.P.w171634.w657218 hu)
  let F : (Fin n → ℂ) → ℂ := fun z => w389865 θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (w449642 n) := (w425506 θ i k).sub_const κ
  have h0 : ∀ u ∈ v017302, F (X.α0.β u) = 0 := by
    refine ((hγs w704652 w195375) F hF).1 fun u hu => ?_
    show w427552 θ i k (w040099 (w142515 w704652) w704652) u - κ = 0
    rw [w426660 u hu, sub_self]
  obtain ⟨⟨w674276, w047994, -, hg1, e1, he1, hx1⟩, -⟩ := w663138 n X i hi
  have h1 : ∀ u ∈ v017302, w427552 θ i k (w040099 w674276 w047994) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have w429416 : 1 ≤ w047994.e i := by
    have h := congrFun hx1 0
    simp only [w162896, v728589, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have w918091 : w047994.e i = 0 := by omega
    rw [w918091] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := w644729 θ i k w674276 w047994
  have w336326 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ v017302 := by simp [v017302, hy]
      have := hK w429416 _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, w336326, sub_zero] at this
  exact this

end

end w099071.I.w620821
