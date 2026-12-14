module

public import P.M92508

import P.M50574
import P.M94857
import P.M81169

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w664926)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.w368836
export _root_.w357961.w080701.w368836 (w627729)
end w357961.w534253.w357961.w080701.w368836
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w199037 w660159 w715694 w831518 w710531 w794165)
export _root_.w357961.w080701 (w436754 w717349 w778117)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

section Cone

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type}

theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := w357961.w080701.w715694 u

theorem w660159 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v :=
  w357961.w080701.w660159 h

theorem w862102 {𝒦 : Set X} (h : w062227 𝒦) : w848504 𝒦 := h.w734597

theorem w593003 {𝒦 : Set X} (h : w062227 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.w593003 ha hb hc hd

theorem w761187 {𝒦 : Set X} (h : w062227 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ s, v i ∈ 𝒦) : w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i :=
  (h.w761187 hu w573381).symm

theorem w632751 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (w199037 x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (w199037 x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    v767560.w783880 _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (w199037 v N); have := s v (w199037 u N); rw [e, e] at *
  have := dist_comm (w199037 u N) (w199037 v N); have := @dist_nonneg _ _ (w199037 u N) (w199037 v N)
  exact dist_le_zero.1 (by nlinarith)

theorem w620398 {x y : X} (h : w225675 x ≤ w225675 y) (h' : w225675 y ^ 2 ≤ w530770 x y) : x = y :=
  w539883.w620398 (by nlinarith [pow_le_pow_left₀ (w603083 x) h 2])

end Cone

section w560912

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w853008 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    w381257 {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold w381257; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w360789]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact w661912 _ _

theorem w540025 (u : Fin 2 → M.F) : w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact w853008 (by decide) u

theorem w834096 (x y : M.F) (c : ℝ≥0) : w530770 x (c • x ⊞₂ y) = c * w225675 x ^ 2 + w530770 x y := by
  rw [(w717349 x y).add (c • x) ⟨c, 0, by simp [w360789]⟩ y ⟨0, 1, by simp [w661912, w360789]⟩
    x ⟨1, 0, by simp [w360789]⟩, w659468, w206583]

theorem w279383 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (w199037 x) atTop (𝓝 x₀))
    (hy : Tendsto (w199037 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ w962642 w801444, w560912.w880964 w962642 w801444 ∧ (∀ i ≤ N, w560912.w746031 w962642 w801444 (y i) ∧ w623087 w962642 (x i) (y i)) ∧
      w831518 Ξ x₀ y₀ ≤ w831518 w962642 x₀ y₀) : w225675 x₀ ^ 2 + w831518 Ξ x₀ y₀ ^ 2 ≤ w225675 y₀ ^ 2 := by
  have key : ∀ N, w225675 (w199037 x N) ^ 2 +
      max (w831518 Ξ x₀ y₀ - dist x₀ (w199037 x N) - dist (w199037 y N) y₀) 0 ^ 2 ≤ w225675 (w199037 y N) ^ 2 :=
      fun N => by
    obtain ⟨w962642, w801444, ho, hk, hle⟩ := h N
    have b := w778117 ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, w199037 (fun i => z (min i N)) N = w199037 z N := fun z =>
      w632751 fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (w831518 Ξ x₀ y₀ - dist x₀ (w199037 x N) - dist (w199037 y N) y₀) 0 ≤
        w831518 w962642 (w199037 x N) (w199037 y N) := max_le (by
          linarith [w436754 w962642 x₀ (w199037 x N) y₀, w436754 w962642 (w199037 x N) (w199037 y N) y₀,
            w710531 w962642 x₀ (w199037 x N), w710531 w962642 (w199037 y N) y₀]) (w794165 _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (w794165 Ξ x₀ y₀)] at this

end w560912

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w855205 {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 (w063112.w664926 h h')

theorem w523873 {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 (e ∘ E) :=
  w063112.w523873 h e

theorem w882778 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : Indep E E' :=
  (w250976.1 h).2.2

theorem w812984 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E := (w250976.1 h).1

theorem w949131 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E' :=
  (w250976.1 h).2.1

theorem w160262 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 (v908891 E' E) :=
  w063112.w523873 h (Equiv.prodComm Γ Δ)

theorem w082672 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 E fun ω => E ω + E' ω) :=
  w063112.w523873 h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem w298491 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 E' fun ω => E ω + E' ω) :=
  w063112.w523873 h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem w426155 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → Γ}
    (h : w369767 fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (w250976.1 (w063112.w523873 h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : w058570 K}

theorem w614683 (g : w328301) (Ξ x y : W.M.F) : w831518 (g • Ξ) (g • x) (g • y) = w831518 Ξ x y := by
  simp only [w831518, w058570.v050755]
  congr 1; funext t
  rw [← W.w527087, ← W.w648701, ← W.w648701, (W.w342734 g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem w316527 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x)
    (hx : v050344 Z x) (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u :=
  w368836.w627729 h hN hx hy hu

theorem w980544 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z' Z) {Ξ w264715 x y : W.M.F} (hN : w521195 w264715)
    (w234234 : v050344 Z' w264715) (w943557 : v050344 Z Ξ) (hx : v050344 Z x) (hy : v050344 Z y) :
    w831518 (Ξ ⊞₂ w264715) x y = w831518 Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (w140289 (X := W.M.F) Z).1
  have ht : v050344 Z (t • Ξ) := c.smul t Ξ w943557
  have ht' : v050344 Z' (t • w264715) := (w140289 (X := W.M.F) Z').1.smul t w264715 w234234
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, v050344 Z z → z ⊞₂ t • (Ξ ⊞₂ w264715) = t • w264715 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [w658576, w661912 z, w661912 (t • Ξ) (t • w264715), ← (w408906 h hN' ht' ht hz).2,
      w661912 (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (w408906 h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end w357961.w534253.w357961.w080701.w115140
