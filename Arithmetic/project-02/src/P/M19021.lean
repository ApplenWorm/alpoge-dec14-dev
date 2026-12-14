import P.M40050

namespace w439130.w902588.v581810

open scoped Classical

namespace w343804

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w710134 (P : w877358 k F) (z : F) {i : ℤ} {f : F} (h : i < P.v121985 f) : P.v010477 z i f = 0 := by
  unfold w877358.v010477; rw [if_pos h]

theorem w082752 (P : w877358 k F) (z f : F) (i : ℤ) : (P.v891008 z f).coeff i = P.v010477 z i f := by
  have hb : BddBelow (Function.support fun i => P.v010477 z i f) := by
    refine ⟨P.v121985 f, fun l hl => ?_⟩
    by_contra h
    exact hl (w710134 P z (lt_of_not_ge h))
  unfold w877358.v891008
  rw [dif_pos hb.isWF.isPWO]

theorem w096560 (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.v511322] at hz; exact absurd hz (by norm_num)

end w343804

open w343804 in
theorem w265818 : w889545 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.w633397; have hA := hC.w252861; have hK := hC.w041664; have hV := hC.w701526
  obtain ⟨φ, hφ, w836293⟩ := hC.w695463 k F P z hz
  have hc : ∀ i f, P.v010477 z i f = (φ f).coeff i := fun i f => by rw [hφ, w082752]
  have z0 := w096560 P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.v010477 z i (c • f) = c * P.v010477 z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have w915672 : ∀ (i j : ℤ) f, P.v010477 z i (z ^ j * f) = P.v010477 z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, w836293, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have w905775 : ∀ i c, P.v010477 z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have w383179 : ∀ i f, P.v494659 i f ↔ ∀ l < i, P.v010477 z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.w919951, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.w428718 hf]
      obtain ⟨h1, h2⟩ := hC.w604795 k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have w548892 : ∀ f, P.v494659 0 f → P.val f = P.v010477 z 0 f := by
    intro f hf
    have h1 := P.w086193 hV hf
    have hg : P.v494659 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.v494659 (-1) z⁻¹ := Or.inr (by rw [P.w926864 hM z0, hz])
      simpa using P.w058150 hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.w368870 k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, w915672, w905775, w383179, ?_, w548892, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.w992032 hK hC.w348956 hC.w302471 hC.w381394 P hz).1
    let a : Derivation ℤ F F := v048733 X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, v048733]
    have h := (hC.w078483 k F P z a 0 hz ha).2 f i
    have w852336 : a z = 1 := by simp [a, v048733, hD]
    have haf : a f = X.D f / X.D z := by simp [a, v048733, div_eq_inv_mul]
    rw [haf, w852336, P.v976526 hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have w206465 : ∀ j : ℤ, P.v010477 z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using w905775 j 1
    simp only [w206465, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [w710134 P z (show i + 1 < P.v121985 f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.v494659 (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.w674486 hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.v010477 z m h = P.v010477 z 0 (z ^ (-m) * h) := fun m h => by
      rw [w915672]; ring_nf
    have hf' : P.v494659 0 (z ^ (-i) * f) := by simpa using P.w058150 hM (hzi i) hf
    have hg' : P.v494659 0 (z ^ (-j) * g) := by simpa using P.w058150 hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← w548892 _ hf', ← w548892 _ hg', ← w548892 _ (by simpa using P.w058150 hM hf' hg'),
      P.v939105 hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.w992032 hK hC.w348956 hC.w302471 hC.w381394 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.w919951]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.w428718 hq, P.w428718 hq', P.w620740 hM hq (zpow_ne_zero _ hD), P.w674486 hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.w250432 k F X P P.v901826 z f (P.w768506 hC.w477299) hz
