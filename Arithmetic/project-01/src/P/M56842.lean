module
public import P.M11396

public section

namespace w439130.w611278.w141474

open w439130.v587466

private theorem w702849 {K : Type} [Field K] [CharZero K] (σ : K →+* K) {x y : K}
    {a b : ℤ} (hx : σ x = 2 ^ a * x) (hy : σ y = 2 ^ b * y) :
    σ (x * y) = 2 ^ (a + b) * (x * y) := by
  rw [map_mul, hx, hy, zpow_add₀ two_ne_zero]
  ring

private theorem w353417 {A : Type} [Ring A] {S : Set A}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) {x y : A} (hx : x ∈ AddSubgroup.closure S)
    (hy : y ∈ AddSubgroup.closure S) : x * y ∈ AddSubgroup.closure S := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx' =>
    induction hy using AddSubgroup.closure_induction with
    | mem y hy' => exact AddSubgroup.subset_closure (hS x hx' y hy')
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

variable {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] {g : ℕ}
  (F : w558219 R K g) {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
  [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] {e : ℕ}

private theorem w197864
    (he : F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h) :
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨n, r, hb⟩ := IsLocalization.Away.surj h b
  obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
  set u := IsLocalization.Away.invSelf (S := B) h
  have hu : algebraMap B K u = (algebraMap R K h)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [IsScalarTower.algebraMap_apply R B K, ← map_mul, IsLocalization.Away.mul_invSelf,
      map_one]
  have w462571 : F.scale ((algebraMap R K h) ^ n) = 2 ^ ((e * n : ℕ) : ℤ) * algebraMap R K h ^ n := by
    rw [map_pow, he, mul_pow, ← pow_mul, zpow_natCast]
  have hinv : F.scale (algebraMap B K (u ^ n)) =
      2 ^ (-((e * n : ℕ) : ℤ)) * algebraMap B K (u ^ n) := by
    rw [map_pow, hu, inv_pow, map_inv₀, w462571, mul_inv, zpow_neg]
  have hsum : b = ∑ d ∈ Finset.range D, algebraMap R B (c d) * u ^ n := by
    rw [← Finset.sum_mul, ← map_sum, ← hb, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  rw [hsum]
  refine sum_mem fun d _ => AddSubgroup.subset_closure
    (Set.mem_iUnion.2 ⟨d + -((e * n : ℕ) : ℤ), ?_⟩)
  have hd : F.scale (algebraMap B K (algebraMap R B (c d))) =
      2 ^ (d : ℤ) * algebraMap B K (algebraMap R B (c d)) := by
    rw [← IsScalarTower.algebraMap_apply, zpow_natCast]
    exact hc d
  rw [Set.mem_ofPred_eq, map_mul]
  exact w702849 F.scale hd hinv

private theorem w128205
    (he : F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h) {s : Set K}
    (hs : ∀ x ∈ s, F.scale x = x) (hst : Algebra.adjoin B s ≤ w208618 B F.coord) {x : K}
    (hx : x ∈ Algebra.adjoin B s) :
    (⟨x, hst hx⟩ : w208618 B F.coord) ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : w208618 B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ Algebra.adjoin B s}) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine AddSubgroup.subset_closure ⟨Set.mem_iUnion.2 ⟨0, ?_⟩, Algebra.subset_adjoin hx⟩
    simp [hs x hx]
  | algebraMap b =>
    have hb : b ∈ AddSubgroup.closure
        (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) :=
      w197864 (B := B) F h he ▸ AddSubgroup.mem_top b
    have w428092 := AddSubgroup.mem_map_of_mem (algebraMap B (w208618 B F.coord)).toAddMonoidHom hb
    rw [AddMonoidHom.map_closure] at w428092
    refine AddSubgroup.closure_mono ?_ w428092
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hb
    exact ⟨Set.mem_iUnion.2 ⟨d, hd⟩,
      show algebraMap B K b ∈ Algebra.adjoin B s from Subalgebra.algebraMap_mem _ b⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy =>
    refine w353417 ?_ hx hy
    rintro v ⟨w573381, hv'⟩ w ⟨hw, hw'⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 w573381
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hw
    exact ⟨Set.mem_iUnion.2 ⟨a + b, w702849 F.scale ha hb⟩,
      show (v : K) * w ∈ Algebra.adjoin B s from mul_mem hv' hw'⟩

theorem w382818 : w994629 := by
  intro R K _ _ _ _ g F B _ _ _ _ h _ e he
  have hfix (c : F.w069212) (a : F.w069212) :
      F.scale (F.coord a / F.coord c) = F.coord a / F.coord c := by
    rw [map_div₀, F.w262637, F.w262637]
  refine ⟨w197864 F h he, eq_top_iff.2 fun v _ => ?_, fun c v w573381 => ?_⟩
  · exact AddSubgroup.closure_mono Set.inter_subset_left
      (w128205 F h he (by rintro _ ⟨p, rfl⟩; exact hfix p.2 p.1) le_rfl v.2)
  · exact w128205 F h he (by rintro _ ⟨a, rfl⟩; exact hfix c a)
      (w550644 B F.coord c) w573381

end w439130.w611278.w141474
