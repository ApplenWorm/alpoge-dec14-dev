import P.M89898

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

namespace w481288

variable {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K]

theorem w600473 (hC : w325526) (Q : w877358 w687479 K) {n : ℤ} (c : w687479) {a : K} (h : Q.v494659 n a) :
    Q.v494659 n (algebraMap w687479 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap w687479 K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.w633397 w687479 K Q _ _ hc' ha, hC.w041664 w687479 K Q c hc, zero_add]
  exact h

theorem w305260 (hC : w325526) (Q : w877358 w687479 K) {n : ℤ} {a b : K} (ha : Q.v494659 n a)
    (hb : Q.v494659 n b) : Q.v494659 n (a - b) := by
  have hb' : Q.v494659 n (-b) := by simpa using w600473 hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.w252861 w687479 K Q n a (-b) ha hb'

theorem w479887 (hC : w325526) (Q : w877358 w687479 K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.v494659 n (g i)) : Q.v494659 n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.w252861 w687479 K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem v994837 (hC : w325526) (Q : w877358 w687479 K) {a : K} {c : w687479}
    (h : Q.v494659 1 (a - algebraMap w687479 K c)) : Q.val a = c := by
  have hex : ∃ c : w687479, Q.v494659 1 (a - algebraMap w687479 K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have w573381 : Q.val a = Classical.choose hex := by
    unfold w877358.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [w573381]
  by_contra w713276
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm w713276)
  have h2 : Q.v494659 1 (algebraMap w687479 K (c - Classical.choose hex)) := by
    have h3 := w305260 hC Q hspec h
    rwa [show a - algebraMap w687479 K (Classical.choose hex) - (a - algebraMap w687479 K c) =
      algebraMap w687479 K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.w041664 w687479 K Q _ hcd] at h2
    norm_num at h2

theorem v082918 (hC : w325526) (Q : w877358 w687479 K) {r : ℕ} (f : Fin r → K) (a : Fin r → w687479)
    (hf : ∀ k, Q.v494659 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply v994837 hC
  have e : ∑ k, a k • f k - algebraMap w687479 K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap w687479 K (a k) * (f k - algebraMap w687479 K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact w479887 hC Q _ _ fun k _ => w600473 hC Q _ (hC.w701526 w687479 K Q _ (hf k))

theorem w687552 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → w687479) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w573381 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end w481288

theorem w481288 : w733053 := by
  intro hC w647901 K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have w401770 : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have w123418 : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (w401770 j)
    have hz : w881399 v X b m f Q = 0 := by
      unfold w881399
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have w112245 : ∀ j k, (Q j).v494659 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (w123418 j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (w647901 K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) w687479 := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, w481288.v082918 hC (Q j) f (γ i) (fun k => w112245 j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * w881399 v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold w881399
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have w220495 : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : w687479) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : w687479) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (w401770 i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (w123418 i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun w573381 => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : w687479) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : w687479) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : w687479) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => w220495 σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact w481288.w687552 v w573381 _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (w220495 σ)

end w439130.w893729.v010040
