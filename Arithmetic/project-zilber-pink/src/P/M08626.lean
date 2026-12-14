import P.M25505
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.w355979.w630910
open Matrix Finset w581521.L Module

theorem v680926 (Λ : Finset ℝ) : ∃ φ : ℝ → ℤ, φ 0 = 0 ∧ StrictMonoOn φ Λ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ → φ (a + b) = φ a + φ b := by
  obtain ⟨N, w314287, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ p : Λ × Λ, (p.2.1 - p.1.1)⁻¹ ≤ N := by
    obtain ⟨N, h⟩ := Finite.bddAbove_range fun p : Λ × Λ => (p.2.1 - p.1.1)⁻¹
    exact ⟨|N|, abs_nonneg N, fun p => (h ⟨p, rfl⟩).trans (le_abs_self N)⟩
  obtain ⟨i, j, w842588, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ a : Λ, ((⌊4 * (i * N * a.1)⌋ : ℤ) : ZMod 4) = (⌊4 * (j * N * a.1)⌋ : ℤ) := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (i : ℕ) (a : Λ) => ((⌊4 * (i * N * a.1)⌋ : ℤ) : ZMod 4)
    exact h.lt_or_gt.elim (fun o => ⟨i, j, o, congrFun e⟩) fun o => ⟨j, i, o, congrFun e.symm⟩
  obtain ⟨φ, w425015, K⟩ : ∃ φ : ℝ → ℤ, φ 0 = 0 ∧ ∀ a ∈ Λ, 4 * ((j - i) * N * a) - 1 < 4 * φ a ∧ 4 * φ a < 4 * ((j - i) * N * a) + 1 := by
    refine ⟨fun a => (⌊4 * (j * N * a)⌋ - ⌊4 * (i * N * a)⌋) / 4, by simp, fun a m => ?_⟩
    have := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_cancel' ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).1 (e ⟨a, m⟩)))
    simp only [Int.cast_mul, Int.cast_sub, Nat.cast_ofNat, Int.cast_ofNat] at this
    rw [this]
    constructor <;> linarith [Int.floor_le (4 * (j * N * a)), Int.lt_floor_add_one (4 * (j * N * a)), Int.floor_le (4 * (i * N * a)),
      Int.lt_floor_add_one (4 * (i * N * a))]
  refine ⟨φ, w425015, fun a m b m' l => ?_, fun a m b m' k => ?_⟩
  · have p : 1 ≤ N * (b - a) := (inv_le_iff_one_le_mul₀ (sub_pos.2 l)).1 (hN (⟨a, m⟩, ⟨b, m'⟩))
    have q : (i : ℝ) + 1 ≤ j := by exact_mod_cast w842588
    have : (φ a : ℝ) < φ b := by nlinarith [(K a m).2, (K b m').1, mul_le_mul_of_nonneg_right q (zero_le_one.trans p)]
    exact_mod_cast this
  · have p : (4 * φ (a + b) : ℝ) < 4 * (φ a + φ b) + 3 := by linarith [(K _ k).2, (K a m).1, (K b m').1]
    have q : (4 * (φ a + φ b) : ℝ) < 4 * φ (a + b) + 3 := by linarith [(K _ k).1, (K a m).2, (K b m').2]
    norm_cast at p q
    omega

theorem v121985 : w453838 := fun n L p d top => by
  classical
  obtain ⟨ι, _, b, l, hl⟩ : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ (w295602 n ℂ)) (l : ι → ℝ), ∀ i, p *ᵥ b i = (l i : ℂ) • b i := by
    obtain ⟨s, s1, s2, w624511⟩ := exists_linearIndependent ℂ {v : w295602 n ℂ | ∃ t : ℝ, p *ᵥ v = (t : ℂ) • v}
    have := w624511.finite_of_isNoetherian
    choose l hl using fun v : s => s1 v.2
    refine ⟨s, Fintype.ofFinite s, Basis.mk w624511 ?_, l, fun i => by rw [Basis.mk_apply]; exact hl i⟩
    rw [Subtype.range_coe, s2, ← top]
    exact iSup_le fun t v m => Submodule.subset_span ⟨t, End.mem_eigenspace_iff.1 m⟩
  have ext : ∀ {A B : w427199 n ℂ}, (∀ i, A *ᵥ b i = B *ᵥ b i) → A = B := fun h => toLin'.injective (b.ext h)
  obtain ⟨φ, w425015, φm, w535676⟩ := v680926 (insert 0 (univ.image l))
  have lm : ∀ i, l i ∈ insert 0 (univ.image l) := fun i => mem_insert_of_mem (mem_image_of_mem l (mem_univ i))
  obtain ⟨P, hP⟩ : ∃ P : ℤ → w427199 n ℂ, ∀ k i, P k *ᵥ b i = if φ (l i) = k then b i else 0 :=
    ⟨fun k => LinearMap.toMatrix' (b.constr ℂ fun i => if φ (l i) = k then b i else 0), fun k i =>
      (toLin'_apply _ _).symm.trans (by rw [toLin'_toMatrix', b.constr_basis])⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ → ℝ, ∀ a ∈ insert 0 (univ.image l), t (φ a) = a := ⟨_, φm.injOn.leftInvOn_invFunOn⟩
  have off : ∀ k ∉ univ.image fun i => φ (l i), P k = 0 := fun k m => ext fun i => by
    rw [hP, if_neg fun e => m (mem_image.2 ⟨i, mem_univ i, e⟩), zero_mulVec]
  have sj : ∀ k ∈ (insert 0 ↑(univ.image fun i => φ (l i)) : Set ℤ), ∃ a ∈ insert 0 (univ.image l), φ a = k := by
    rintro k (rfl | m)
    · exact ⟨0, mem_insert_self _ _, w425015⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 m
      exact ⟨_, lm i, rfl⟩
  refine ⟨univ.image fun i => φ (l i), P, t, ⟨ext fun i => ?_, off, fun k k' o => ext fun i => ?_, fun k k' m x o => ?_⟩,
    fun k m k' m' o => ?_, (congrArg t w425015).symm.trans (ht 0 (mem_insert_self _ _)), fun k => ext fun i => ?_⟩
  · simp [sum_mulVec, hP]
  · rw [← mulVec_mulVec, hP, zero_mulVec]
    split_ifs with e
    · rw [hP, if_neg (e.trans_ne o.symm)]
    · exact mulVec_zero _
  · by_cases z' : m ∈ univ.image fun i => φ (l i)
    swap
    · rw [off m z', zero_mul, zero_mul]
    obtain ⟨z, -, rfl⟩ := mem_image.1 z'
    rw [← b.sum_repr x, mulVec_sum, w963047, mul_sum, sum_mul]
    refine sum_eq_zero fun i _ => ext fun j => ?_
    rw [mulVec_smul, w758509, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, hP, hP, zero_mulVec]
    refine smul_eq_zero_of_right _ ?_
    split_ifs with e e'
    · have w728383 : P (φ (l z)) * p = (l z : ℂ) • P (φ (l z)) := ext fun i => by
        rw [← mulVec_mulVec, hl, mulVec_smul, smul_mulVec, hP]
        split_ifs with e
        · rw [φm.injOn (lm i) (lm z) e]
        · rw [smul_zero, smul_zero]
      have := congrArg (fun A => P (φ (l z)) *ᵥ A *ᵥ b j) (d (b i))
      simp only [sub_mulVec, mulVec_sub, ← mulVec_mulVec, hl, w758509, mulVec_smul, smul_mulVec] at this
      rw [mulVec_mulVec _ _ p, w728383, smul_mulVec, ← sub_smul, ← sub_eq_zero, ← sub_smul] at this
      refine (smul_eq_zero.1 this).resolve_left fun q => o ?_
      have q' : l z = l i + l j := by
        norm_cast at q
        linarith
      rw [q', w535676 _ (lm i) _ (lm j) (q' ▸ lm z), e, e']
    all_goals simp [w611040]
  · obtain ⟨a, u, rfl⟩ := sj k m
    obtain ⟨a', u', rfl⟩ := sj k' m'
    rw [ht a u, ht a' u']
    exact (φm.lt_iff_lt u u').1 o
  · rw [← mulVec_mulVec, smul_mulVec, hP]
    split_ifs with e
    · rw [hl, ← e, ht _ (lm i)]
    · rw [mulVec_zero, smul_zero]

end w581521.w355979.w630910
