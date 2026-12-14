module

public import P.M39656
import P.M95271

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M N : w322504.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : w560912.w880964 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem w685737 :
    (w231339 p h j θ ϱ).z = w381057 (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).v933416 θ) :=
  (w842200 p h j θ ϱ).z
theorem w476594 {x} (hx : w560912.w746031 n n' x) :
    w560912.w746031 (w231339 p h j θ ϱ).z (w231339 p h j θ ϱ).z' x :=
  (w842200 p h j θ ϱ).w990904 hx
theorem w720205 : w560912.w746031 n n' (w231339 p h j θ ϱ).z ∧ w560912.w746031 n n' (w231339 p h j θ ϱ).z' :=
  (w842200 p h j θ ϱ).w403448
theorem w430623 {u u'} (hu : w560912.w880964 u u') (h₁ : w560912.w746031 u u' n)
    (h₂ : w560912.w746031 u u' n') :
    w560912.w746031 u u' (w231339 p h j θ ϱ).z ∧ w560912.w746031 u u' (w231339 p h j θ ϱ).z' :=
  (w842200 p h j θ ϱ).w355681 hu h₁ h₂
theorem w084261 (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (h' : w560912.w880964 (w322504.w842033 φ hφ n) (w322504.w842033 φ hφ n')) :
    (w231339 p h' j θ ϱ).z = w322504.w842033 φ hφ (w231339 p h j θ ϱ).z ∧
      (w231339 p h' j θ ϱ).z' = w322504.w842033 φ hφ (w231339 p h j θ ϱ).z' := by
  have hz : (w231339 p h' j θ ϱ).z = w322504.w842033 φ hφ (w231339 p h j θ ϱ).z := by
    rw [w685737, w685737]
    exact (w211425 _ hφ _ _ _ _ _).symm
  refine ⟨hz, (w842200 p h' j θ ϱ).w241455 ?_ ((w391645 φ hφ).2 (w720205 h j θ ϱ).2)⟩
  exact hz ▸ (w253856 φ hφ).2 (v174840.w224517 _)
theorem w418180 (hM : M.v296260 = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (w231339 p h j θ ϱ).z) n ≤ dist n (n.v311397 ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (w231339 p h j θ ϱ).z') n' ≤ dist n (n.v311397 ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (w842200 p h j θ ϱ).v591684 hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem w652989 (w484989 : M.v296260 = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, w919496.v560712 (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.v311397 A) + dist y (y.v311397 A) + 2 * A * √η :=
  w560912.w074529 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem w488648 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β)
    (ξ : w250134 p M) (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w150348 J : ℕ, 0 < J ∧ ∀ ϱ ≥ w150348, ∀ j, ∃ (e : w904492.v174840 M) (c : Fin J → w904492.v174840 M),
      (∀ S, w560912.w911999 (α ⊞₂ β) (α' ⊞₂ β') S → w560912.w911999 e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = w381057 R (κ • (α ⊞₂ β))) ∧
      (∀ i, w352155 e (c i) fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨w150348, J, w513829, main⟩ := w522309 (p := p) hM H hβ ξ hξ s hε
  exact ⟨w150348, J, w513829, fun ϱ w041845 j => let ⟨e, c, κ, R, _, he, hc, w305471⟩ := main ϱ w041845 j
    ⟨e, c, he.w625158, ⟨κ, R, by rw [he.z, w560912.w352774]⟩, hc, w305471⟩⟩
theorem w409606 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β)
    (ξ : w250134 p M) (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K)
    (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β'))) (z : N.F)
    (hz : w560912.w746031 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ w150348 : ℕ, ∀ ϱ ≥ w150348, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      w530770 (d.w392085 (ξ.w467236 j s (w231339 p hβ j θ' ϱ))) z - ε ≤
        w530770 (d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j θ ϱ))) z := by
  obtain ⟨w150348, main⟩ := w667363 (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨w150348, fun ϱ w041845 j => (main ϱ w041845 j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end w357961.w080701
