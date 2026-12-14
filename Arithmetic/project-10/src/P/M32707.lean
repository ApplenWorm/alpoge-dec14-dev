module

public import P.M64867

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem w866856 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c ≤ w359321.w467236 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (v146988 _ (inf_le_inf_right _ (w657597.w724590 h g _))) _)

theorem w450087 (hg : g.det ≠ 0) (c : v174840 M) (S : M.Sub Unit) : (w657597.const S).w467236 g c = c.w888118 Unit S := by
  refine w322504.w481802 ?_ (by rw [w304464 hg, w657597.w729159, c.w947992])
  rw [w307210, w618373]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (w876561 fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := w549712.1 hw
  rw [w657597.w494597 S hg, w380618] at hx
  exact w688056.2 ⟨x j, w362631.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : v174840 M} {m : ℤ} (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m))
include hz hz'

omit hz' in
private theorem w665388 (k : ℤ) : v512875 c'.z k = v512875 c.z (k - m) := by
  rw [hz, v512875, w560912.w328518, w597385 _ (Int.cast_sub k m).symm]

omit hz in
private theorem w353272 (k : ℤ) : v512875 c'.z' k = v512875 c.z' (k + m) := by
  rw [hz', v512875, w560912.w328518, w597385 _ (m := k + m) (by simp)]

theorem w160183 (hg : g.det ≠ 0) (𝔟 : w657597 M) : v288850 𝔟 g c' = v288850 𝔟 g c := by
  have e : ∀ n N, w247121 (v512875 c'.z) n (N + m) = w247121 (v512875 c.z) n N := fun n N =>
    congrArg w264436 (funext fun i => by rw [w665388 hz]; congr 1; ring)
  have e' : ∀ n N, v930599 c' n (N + m) = v930599 c n N := fun n N =>
    congrArg w264436 (funext fun i => by simp only [w665388 hz, w353272 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← w584128 𝔟 hg h.1.1 h.1.2, ← w584128 𝔟 hg h.2.1 h.2.2, lead, lead, v762676, v762676, add_right_comm, e, e, e']

theorem w512341 (S : M.Sub Unit) : (swap c').w888118 Unit S = (swap c).w888118 Unit S := by
  rw [w618373, w618373, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ v512875 (swap c).z k) ⊔ v512875 (swap c).z (k + 1)) ⊓ v512875 (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, w665388 hz, w353272 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem w832619 (hg : g.det ≠ 0) (𝔟 : w657597 M) : 𝔟.w467236 g c' = 𝔟.w467236 g c := by
  rw [w069220, w069220, w160183 hz hz' hg, w512341 hz hz']
end Cells

theorem w727116 (hg : g.det ≠ 0) (𝔟 : w657597 M) {c c' : v174840 M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.w467236 g c' = 𝔟.w467236 g c :=
  w832619 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem w829192 (hg : g.det ≠ 0) (𝔟 : w657597 M) {c : v174840 M} (hz : c.z = 0) : 𝔟.w467236 g c = 𝔟.v892529 (w110438 g) := by
  have hp : w110438 g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine w322504.w481802 ?_ (by rw [w304464 hg, 𝔟.w453610 hp])
  let c₀ : v174840 M := ⟨c.z, c.z', 0, c.w224517, hz ▸ w327685.v665726⟩
  rw [← w727116 hg 𝔟 (c := c) (c' := c₀) rfl rfl, w307210, ← 𝔟.w199389 hg]
  refine iSup_le fun j => inf_le_left.trans (w876561 fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := w549712.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [w876114 c₀.int (by simp), w680132, sub_eq_zero] at h
  exact w677084.2 ⟨x, hx, (w121207 (0 : Fin 1) x).trans h.symm⟩

section w971137
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem w444785 (h : ∀ k < i, y k ∈ U) : v089970 M.W T y i - T i i • y i ∈ U := by
  rw [w830422, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem w708199 (h : ∀ k ≤ i, y k ∈ U) : v089970 M.W T y i ∈ U := by
  rw [← sub_add_cancel (v089970 M.W T y i) (T i i • y i)]
  exact U.add_mem (w444785 hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end w971137

private theorem w513333 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    w741098 τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (w881701 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [w741098, w881701, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem w504714 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : w657597 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.v382616 (τ * g) z R j ≤ 𝔟.v382616 g z R j := by
  have mono := 𝔟.w668166 (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (w122697.2 ?_) le_sup_right
  rw [inf_comm, w657597.w324956, w694147.w140345 mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → w741098 τ e i k = 0 := fun i k hi => by
    rw [w513333 h, ite_eq_right (by omega)]
  have w610183 : w741098 τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [w513333 h, w881701, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (v512875 z (R - i + if i < j then 1 else 0)).v602622 := fun k i hk => by
    have := (w380618 _ _).1 hx'.1 i
    rw [w581434 he, w597385 z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have w324956 : v089970 M.W (trunc K (2 * R + 1) e) (v089970 M.W (w741098 τ e) y) ∈ (𝔟.w324956 g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).v663963 (w741098 g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, v205885, w240270, ← w582074], rfl⟩
  rw [v205885, w690527, w121207, w581434 he]
  rw [w581434 he] at w324956
  refine w549712.2 ⟨_, Submodule.smul_mem _ (w741098 τ e (j.castLE he) (j.castLE he))⁻¹ w324956, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (w708199 hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine w319274 (w394216 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ w610183 (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (w444785 hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine w319274 (w394216 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem w406379 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : w657597 M) (c : v174840 M) : 𝔟.w467236 g' c = 𝔟.w467236 g c := by
  refine w322504.w481802 ?_ (by rw [w304464 hg, w304464 hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have w881442 : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (w504714 w881442 (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end w904492.w122954
end w357961
