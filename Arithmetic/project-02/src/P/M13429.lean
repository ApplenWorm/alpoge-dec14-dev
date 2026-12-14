module

public import P.M82390

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type}

theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
theorem w660159 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w862102 {𝒦 : Set X} (h : w062227 𝒦) : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem w593003 {𝒦 : Set X} (h : w062227 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.v084743 ha hb (h.box _ hc _ hd), h.v084743 ha hc (h.box _ hb _ hd), ← h.v084743 hb hc hd, ← h.v084743 hc hb hd,
    w661912 b c]
theorem w761187 {𝒦 : Set X} (h : w062227 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ s, v i ∈ 𝒦) : w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w715694]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => w573381 i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha hu, w665105 h ha w573381, w665105 h ha fun i hi => h.box _ (hu i hi) _ (w573381 i hi),
      ← ih hu' hv']
    exact w593003 h (hu a (Finset.mem_insert_self a s)) ((w862102 h).w381257 hu')
      (w573381 a (Finset.mem_insert_self a s)) ((w862102 h).w381257 hv')
theorem w632751 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N := by
  refine dist_le_zero.1 (((w270718 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem w620398 {x y : X} (h : w225675 x ≤ w225675 y) (h' : w225675 y ^ 2 ≤ w530770 x y) : x = y := by
  simpa using w966426 (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section w560912
variable {K : Type} [Field K] {M : w322504.{0} K}
theorem w853008 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    w381257 {a, b} u = u a ⊞₂ u b := by
  have flat := w717349 (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [w665105 flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [w381257]
theorem w540025 (u : Fin 2 → M.F) : w381257 Finset.univ u = u 0 ⊞₂ u 1 :=
  w853008 (a := 0) (b := 1) (by decide) u
theorem w834096 (x y : M.F) (c : ℝ≥0) : w530770 x (c • x ⊞₂ y) = c * w225675 x ^ 2 + w530770 x y := by
  rw [(w717349 x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, w659468, w206583]

theorem w279383 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (w199037 x) atTop (𝓝 x₀))
    (hy : Tendsto (w199037 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ w962642 w801444, w560912.w880964 w962642 w801444 ∧ (∀ i ≤ N, w560912.w746031 w962642 w801444 (y i) ∧ w623087 w962642 (x i) (y i)) ∧
      w831518 Ξ x₀ y₀ ≤ w831518 w962642 x₀ y₀) : w225675 x₀ ^ 2 + w831518 Ξ x₀ y₀ ^ 2 ≤ w225675 y₀ ^ 2 := by
  have w507255 : Continuous (w225675 : M.F → ℝ) := by unfold w225675; fun_prop
  have step : ∀ N, w225675 (w199037 x N) ^ 2 + (max (w831518 Ξ x₀ y₀ - dist x₀ (w199037 x N) - dist (w199037 y N) y₀) 0) ^ 2 ≤
      w225675 (w199037 y N) ^ 2 := fun N => by
    obtain ⟨w962642, w801444, w224517, w305471, le⟩ := h N
    have d3 := w778117 w224517 (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (w305471 _ (min_le_right i N)).1) (fun i => (w305471 _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, w199037 (fun i => z (min i N)) N = w199037 z N := fun z =>
      w632751 fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := w436754 w962642 x₀ (w199037 x N) y₀
    have t₂ := w436754 w962642 (w199037 x N) (w199037 y N) y₀
    have l₁ := w710531 w962642 x₀ (w199037 x N)
    have l₂ := w710531 w962642 (w199037 y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact w794165 _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((w507255.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((w507255.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (w794165 _ _ _)] at lim
end w560912

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem w855205 {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem w523873 {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 (e ∘ E) := h.comp (w546029 e)
theorem w882778 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : Indep E E' := (w250976.1 h).2.2
theorem w812984 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E := (w250976.1 h).1
theorem w949131 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E' := (w250976.1 h).2.1
theorem w160262 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 (v908891 E' E) :=
  w523873 h (Equiv.prodComm _ _)
theorem w082672 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 E fun ω => E ω + E' ω) := w523873 h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem w298491 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using w082672 (w160262 h)
theorem w426155 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → Γ} (h : w369767 fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  w882778 (w523873 h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : w058570 K}
theorem w614683 (g : w328301) (Ξ x y : W.M.F) : w831518 (g • Ξ) (g • x) (g • y) = w831518 Ξ x y := by
  simp only [w831518, ← smul_comm g, ← w497732, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem w316527 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  simpa using (w986775 h hN (x' := 0) (fun p _ => (w468558 p).le) (by simpa using hN) hx
    (w140289 Z).1.zero hy hu).2.1
theorem w980544 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z' Z) {Ξ w264715 x y : W.M.F} (hN : w521195 w264715) (w234234 : v050344 Z' w264715)
    (w943557 : v050344 Z Ξ) (hx : v050344 Z x) (hy : v050344 Z y) : w831518 (Ξ ⊞₂ w264715) x y = w831518 Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (w140289 (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (w140289 (X := W.M.F) Z').1.smul t _ w234234
  have assoc : ∀ z, v050344 Z z → z ⊞₂ t • (Ξ ⊞₂ w264715) = t • w264715 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [w658576, w661912 z (t • Ξ), (w408906 h hN' fix' (cone.smul t _ w943557) hz).2, w661912 z,
      w661912 (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (w408906 h hN' fix' (cone.box _ hx _ (cone.smul t _ w943557)) (cone.box _ hy _ (cone.smul t _ w943557))).1
end Model

end w357961.w080701.w115140
