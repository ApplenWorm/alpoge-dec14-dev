module

public import P.M75933

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M N : w322504.{0} K}

theorem w924841.w209083 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : w904492.v174840 M} (he : w924841 V V' κ θ R e)
    (hκ : κ ≠ 0) (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 V) (d.w392085 V')) :
    ∃ e' : w904492.v174840 N, w924841 (d.w392085 V) (d.w392085 V') κ θ R e' ∧ e'.z = d.w392085 e.z ∧ e'.z' = d.w392085 e.z' := by
  obtain ⟨e', w681963⟩ := w744628 hd hκ θ R
  have hz : e'.z = d.w392085 e.z := by
    rw [w681963.z, he.z]
    exact (w211425 _ _ _ R κ θ V).symm
  obtain ⟨w990904, prod, -⟩ := w033369 d hd he.w403448.2
  refine ⟨e', w681963, hz, w681963.w241455 (w097547 ?_ ?_) w990904⟩
  · rw [hz, w305770, w305770, (w098175 e.w224517).1]
  · rw [hz, w305770, ← (w098175 e.w224517).2.1]
    exact (w560912.w293785 _ _ _ (by rw [w044525, w044525 V]; exact prod.le) (he.w607080 hκ)).le

theorem w729772 {e : w904492.v174840 M} {e' : w904492.v174840 N} (d : w322504.w976979 M N) (hR : e'.R = e.R) (hz : e'.z = d.w392085 e.z)
    (hz' : e'.z' = d.w392085 e.z') {S : M.Sub Unit} (hS : w560912.w911999 e.z e.z' S)
    (hS' : w560912.w911999 e'.z e'.z' (d.w779923 Unit S)) {m : ℤ} (hm : m ∈ w370625 e') :
    d.w779923 Unit S ⊓ w189907 e' m = d.w779923 Unit (S ⊓ w189907 e m) := by
  have le : ∀ m, d.w779923 Unit (S ⊓ w189907 e m) ≤ d.w779923 Unit S ⊓ w189907 e' m := fun m => by
    rw [w189907, w189907, hz, hz']
    exact ((d.w779923 Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.w779923 Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ w370625 e', val (d.w779923 Unit (S ⊓ w189907 e m)) = ∑ m ∈ w370625 e', val (d.w779923 Unit S ⊓ w189907 e' m) := by
    rw [← w738743 hS', w370625, hR]
    simp only [w322504.w230914, d.w554937]
    exact (w738743 hS).symm
  exact (w919496.w088851 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => w919496.w472769 (le m)).1 sum m hm).ge).symm

theorem w264518 {ι : Type} [Fintype ι] {e : w904492.v174840 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, w560912.w746031 e.z e.z' (x i)) (hy : ∀ i, w560912.w746031 e.z e.z' (y i)) (hz : w560912.w746031 e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ w370625 e, ∀ t, (x i).step t ⊓ w189907 e m = (y (σ m i)).step t ⊓ w189907 e m) :
    ∑ i, w530770 (x i) z = ∑ i, w530770 (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => w560912.w447700 (x i) z,
    Finset.sum_congr rfl fun i _ => w560912.w447700 (y i) z,
    ← integral_finsetSum _ fun i _ => w560912.w527455 _ z,
    ← integral_finsetSum _ fun i _ => w560912.w527455 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, w123922 (hx _ t) hz, w123922 (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => w530770 (w560912.v777704 ((y i).step t ⊓ w189907 e m)) z

private theorem w747875 {J : ℕ} (w513829 : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 w513829
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : w143928 K} {α α' β β' : M.F}
theorem w667363 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β) (ξ : w628217 Λ M)
    (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) (d : w322504.w976979 M N)
    (hd : w560912.w880964 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β'))) (z : N.F)
    (hz : w560912.w746031 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ w150348 : ℕ, ∀ ϱ ≥ w150348, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      w530770 (d.w392085 (ξ.w467236 j s (w231339 p hβ j θ ϱ))) z - ε ≤ w530770 (d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j θ ϱ))) z := by
  have hn := w603083 z
  obtain ⟨w150348, J, w513829, main⟩ := w522309 (p := p) hM H hβ ξ hξ s (show 0 < ε / (w225675 z + 1) by positivity)
  refine ⟨w150348, fun ϱ w041845 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, w305471⟩ := main ϱ w041845 j
  obtain ⟨e', w681963, w337609, w206291⟩ := he.w209083 hκ d hd
  have w474137 : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t) := fun t => he.w990904 (hξ t)
  have w484959 := fun i => ξ.w869116 j s (c i) e.w224517 w474137 (hc i).w990904.1 (hc i).w990904.2
  have w488808 := fun θ => ξ.w869116 j s (w231339 p H.w542027 j θ ϱ) e.w224517 w474137 (H.w720205 he j θ ϱ).1
    (H.w720205 he j θ ϱ).2
  have down : ∀ {x : M.F}, w560912.w746031 e.z e.z' x → w560912.w746031 e'.z e'.z' (d.w392085 x) := fun hx => by
    have w224517 := e'.w224517
    rw [w337609, w206291] at w224517 ⊢
    exact (w033369 d w224517 hx).1
  choose σ hσ fract using w747875 w513829
  have perm : ∑ i, w530770 (d.w392085 (ξ.w467236 j s (c i))) z =
      ∑ i : Fin J, w530770 (d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j ((i : ℕ) / J) ϱ))) z := by
    refine w264518 (fun i => down (w484959 i)) (fun i => down (w488808 _)) (w681963.w990904 hz) hσ fun i m hm t => ?_
    have hR := w681963.range.trans he.range.symm
    refine (w729772 d hR w337609 w206291 (w484959 i t) (down (w484959 i) t) hm).trans
      (Eq.trans ?_ (w729772 d hR w337609 w206291 (w488808 _ t) (down (w488808 _) t) hm).symm)
    rw [w541098 j s ξ w474137 (hc i).w990904 (H.w720205 he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, w530770 (d.w392085 (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ))) z - w530770 (d.w392085 (ξ.w467236 j s (c i))) z ≤
      w225675 z * dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [w044525 _ z, w044525 _ z, dist_comm]
    refine (w000746 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (w704508 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : w225675 z * (J * (ε / (w225675 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, w513829⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => w530770 (d.w392085 (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => w530770 (d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left w305471 hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 w513829)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end w357961.w080701
