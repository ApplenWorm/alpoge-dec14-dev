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
theorem w924841.w209083 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : w904492.v174840 M}
    (he : w924841 V V' κ θ R e) (hκ : κ ≠ 0) (d : w322504.w976979 M N)
    (hd : w560912.w880964 (d.w392085 V) (d.w392085 V')) : ∃ e' : w904492.v174840 N, w924841 (d.w392085 V) (d.w392085 V') κ θ R e' ∧
      e'.z = d.w392085 e.z ∧ e'.z' = d.w392085 e.z' := by
  obtain ⟨e', w681963⟩ := w744628 hd hκ θ R
  have hz : e'.z = d.w392085 e.z := by rw [w681963.z, he.z]; exact (w211425 _ _ _ R κ θ V).symm
  have w776711 := w033369 d hd he.w403448.2
  have hip : w530770 (d.w392085 e.z) (d.w392085 e.z') = w530770 e.z e.z' :=
    w560912.w293785 _ _ _ (by rw [w044525]; exact (w776711.2.1.trans (w044525 _ _)).le)
      (he.w607080 hκ)
  have w224517 : w560912.w880964 e'.z (d.w392085 e.z') := by
    rw [hz]; exact (d.w939713 hip).symm.trans ((congrArg d.w392085 e.w224517).trans d.w401747)
  exact ⟨e', w681963, hz, w681963.w241455 w224517 w776711.1⟩
theorem w729772 {e : w904492.v174840 M} {e' : w904492.v174840 N} (d : w322504.w976979 M N) (hR : e'.R = e.R)
    (hz : e'.z = d.w392085 e.z) (hz' : e'.z' = d.w392085 e.z') {S : M.Sub Unit}
    (hS : w560912.w911999 e.z e.z' S)
    (hS' : w560912.w911999 e'.z e'.z' (d.w779923 Unit S)) {m : ℤ} (hm : m ∈ w370625 e') :
    d.w779923 Unit S ⊓ w189907 e' m = d.w779923 Unit (S ⊓ w189907 e m) := by
  have g := (d.w779923 Unit).mono
  have le : ∀ m, d.w779923 Unit (S ⊓ w189907 e m) ≤ d.w779923 Unit S ⊓ w189907 e' m := fun m => by
    unfold w189907; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : w370625 e' = w370625 e := by rw [w370625, w370625, hR]
  have sum : ∑ m ∈ w370625 e, val (d.w779923 Unit (S ⊓ w189907 e m)) =
      ∑ m ∈ w370625 e, val (d.w779923 Unit S ⊓ w189907 e' m) := by
    rw [← hr, ← w738743 hS', hr, show val (d.w779923 Unit S) = val S from d.w554937 Unit S,
      w738743 hS]
    exact Finset.sum_congr rfl fun m _ => d.w554937 Unit _
  exact (w919496.w088851 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => w919496.w472769 (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem w264518 {ι : Type} [Fintype ι] {e : w904492.v174840 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, w560912.w746031 e.z e.z' (x i)) (hy : ∀ i, w560912.w746031 e.z e.z' (y i))
    (hz : w560912.w746031 e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ w370625 e, ∀ t, (x i).step t ⊓ w189907 e m = (y (σ m i)).step t ⊓ w189907 e m) :
    ∑ i, w530770 (x i) z = ∑ i, w530770 (y i) z := by
  have step : ∀ a, ∑ i, w530770 (w560912.v777704 ((x i).step a)) z = ∑ i, w530770 (w560912.v777704 ((y i).step a)) z :=
    fun a => by
    simp only [w123922 (hx _ a) hz, w123922 (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => w530770 (w560912.v777704 ((y i).step a ⊓ w189907 e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [w560912.w447700 (x _), w560912.w447700 (y _)]
  rw [← integral_finsetSum _ fun i _ => w560912.w527455 _ _,
    ← integral_finsetSum _ fun i _ => w560912.w527455 _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem w747875 {J : ℕ} (w513829 : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast w513829
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : w143928 K} {α α' β β' : M.F}
theorem w667363 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β)
    (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K)
    (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β'))) (z : N.F)
    (hz : w560912.w746031 (d.w392085 (α ⊞₂ β)) (d.w392085 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ w150348 : ℕ, ∀ ϱ ≥ w150348, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      w530770 (d.w392085 (ξ.w467236 j s (w231339 p hβ j θ ϱ))) z - ε ≤
        w530770 (d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j θ ϱ))) z := by
  have n0 := w603083 z
  obtain ⟨w150348, J, w513829, w305471⟩ := w522309 (p := p) hM H hβ ξ hξ s (ε := ε / (w225675 z + 1))
    (div_pos hε (by linarith))
  refine ⟨w150348, fun ϱ w041845 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, w392675, hsum⟩ := w305471 ϱ w041845 j
  obtain ⟨e', w681963, hz₁, hz₂⟩ := he.w209083 hκ d hd
  have ke : ∀ {X}, w560912.w746031 e.z e.z' X → w560912.w746031 e'.z e'.z' (d.w392085 X) := fun hX => by
    rw [hz₁, hz₂]; exact (w033369 d (hz₁ ▸ hz₂ ▸ e'.w224517) hX).1
  have w901032 : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t) := fun t => he.w990904 (hξ t)
  have w724054 := fun τ => H.w720205 (p := p) he j τ ϱ
  have w835748 := fun {c : w904492.v174840 M} (hc : w560912.w746031 e.z e.z' c.z ∧ w560912.w746031 e.z e.z' c.z') =>
    ξ.w869116 j s c e.w224517 w901032 hc.1 hc.2
  choose σ hσ hfr using w747875 w513829
  have perm := w264518 (x := fun i => d.w392085 (ξ.w467236 j s (c i)))
    (y := fun k : Fin J => d.w392085 (ξ.w467236 j s (w231339 p H.w542027 j ((k : ℕ) / J) ϱ)))
    (fun i => ke (w835748 (w392675 i).w990904)) (fun k => ke (w835748 (w724054 _))) (w681963.w990904 hz) hσ fun i m hm t => by
      have gp := fun {c : w904492.v174840 M} hc => w729772 d (w681963.range.trans he.range.symm) hz₁ hz₂
        (w835748 (c := c) hc t) (ke (w835748 hc) t) hm
      rw [w322504.w976979.w120855, w322504.w976979.w120855, gp (w392675 i).w990904, gp (w724054 _),
        w541098 j s ξ w901032 (w392675 i).w990904 (w724054 _)
          (fun t => by simpa only [hfr m i] using (w392675 i).eq m t) t]
  have bound : ∀ x y, w530770 (d.w392085 x) z ≤ w530770 (d.w392085 y) z + w225675 z * dist y x := fun x y => by
    have := d.w178083.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [w044525, w044525 (d.w392085 y)]
    nlinarith [w000746 z (d.w392085 x) (d.w392085 y), dist_comm x y]
  have q : w225675 z * (J * (ε / (w225675 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, w513829⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast w513829)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) (ξ.w467236 j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end w357961.w080701
