import P.M36443
import P.M79783
import P.M14822
import P.M92082
import P.M41859
import P.M42380

section

namespace w403962.w179356.v534810
open w702762
open _root_.NumberField Module

theorem w431476 {S T : Set w061165} {x y : ℝ} (hT : w468562 T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : w468562 S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem w771227 {S : Set w061165} {T : ℕ → Set w061165} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → w468562 (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : w468562 S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have w220495 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have w290392 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) w290392 hε) hC)
  refine w431476 ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum w220495
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem w868730 {C : ℕ → ℕ} (core : w077639 C) : w848634
    (w289005 C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine w431476 (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (w290609.v555161.w899844.w662437
        w290609.v555161.w419242 K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem w486345 {C : ℕ → ℕ} (h : w848634 C) :
    w687192 C :=
  fun g d hd D hD => w431476 (h g d hd D hD)
      (w290609.v555161.w935498.w087104 d D) le_rfl

theorem w174093 {C : ℕ → ℕ} (h : w848634 C) : w156827 C := by
  intro g d hd X hX
  have w966046 : 0 < X := by linarith
  refine w431476 (w771227 (T := w290609.v555161.w935498.w759890 d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (w486345 h g d hd) w966046.le le_rfl
        (w290609.v555161.w935498.w364068 d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add w966046, Real.rpow_one]
  ring

theorem w008701 {C : ℕ → ℕ} (index : w290609.v555161.w590581) (h :
    w848634 C) :
    w921125 C := by
  intro g d a hd ha X hX
  have w966046 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine w431476 (w771227 (T :=
      w290609.v555161.w935498.w868730 d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, w014601, hidx⟩
    obtain ⟨hm0, w413249, hprimes⟩ := w290609.v555161.w917395.w112392 index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine w290609.v555161.w917395.w487512 ha (le_trans ?_ w014601)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast w413249
  · rw [Real.rpow_add w966046]
    ring

end w403962.w179356.v534810
