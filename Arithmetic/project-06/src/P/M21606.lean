import P.M05927
import P.M48751

noncomputable section
namespace w439130.w335420
open w351061 NumberField Module w439130.V w439130.V.w121505 w439130.v875870

namespace w003885

theorem v855644 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w121505.v511997]
  | succ n ih => rw [pow_succ, pow_succ, w121505.v939105 z (pow_mem hx n) hx, ih]

theorem v122144 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := w121505.v939105 z hx hx'
  rw [mul_inv_cancel₀ h0, w121505.v511997] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hPL

theorem v760769 : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem v678537 (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, v760769 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem w335111 {ι : Type} (x : ι → F) : w625083 w x ≤ w.w370835 := by
  unfold w625083
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem w499352 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (w513829 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have w728137 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have w632629 : 0 < J := by
    rcases w513829.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at w728137
      exact absurd w728137 (lt_irrefl 0)
  have w427098 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at w728137
      exact absurd w728137 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have w463900 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' w728137.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) w427098.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at w463900
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have w802658 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at w427098
          exact absurd w427098 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log w802658 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have w579870 : (0 : ℝ) < den := by linarith
  have w894817 : 0 ≤ Real.log B := Real.log_nonneg hB
  have w600512 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have w137697 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right w579870).1 w137697
  linarith

end w003885

open w003885 in
theorem w297595 : w003885 := by
  intro hPL w333706 w790002 F _ _ 𝒢 a L s r Φ t φ κ c h j w N w262821 hfin hcard hreg ht hφ hκ w190862 w661898 hw
  classical
  obtain ⟨hm, w700477, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have w451795 : ∀ f, 𝒢.w799124 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.w799124 2 (L + 1) f⁻¹ := fun f hf =>
    (w333706 F 𝒢 a 2 L).2.2.2.2.1 f w262821 hf
  obtain ⟨⟨l₀, hl₀⟩, w887421⟩ := w661898
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have w035802 : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((w451795 _ (hreg _ (w190862 l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, w121505.v767216, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have w390733 : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * w693344 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ w693344 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, w942868, u, i, rfl, w111295, w115622⟩, w055743, hle⟩ := w790002 F (Fin s) β 𝒢 a L t (fun x : β => x.1) w262821
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, w513829, hb, w573381⟩ := w887421 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, w513829⟩, w573381⟩) w N hw
  have hden := c.den_pos
  have w632629 : w693344 𝒢.D u ≠ 0 := fun h0 => w055743 (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have w018247 : φ ≠ 0 := fun h0 => w055743 (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have w336326 : κ ≠ 0 := fun h0 => w055743 (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have w096076 : φ⁻¹ ∈ 𝒢.z.A := ((w451795 φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((w451795 _ (hreg _ (w190862 l).2)).2).1
  have w332812 := hA κ hκ
  have hφA := hA φ hφ
  have w257781 := hA _ (w190862 l).2
  have w147219 := hA _ (w190862 i).1
  have w817069 := hA _ w115622
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have w004919 : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem w332812 w096076) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * w693344 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (w693344 𝒢.D u) ^ c.den := by
    rw [hq, w121505.v939105 _ (mul_mem (pow_mem w004919 _) (pow_mem w147219 _)) (pow_mem w817069 _),
      w121505.v939105 _ (pow_mem w004919 _) (pow_mem w147219 _), w003885.v855644 _ w004919,
      w003885.v855644 _ w147219, w003885.v855644 _ w817069,
      w121505.v939105 _ (mul_mem w332812 w096076) hji, w121505.v939105 _ w332812 w096076,
      w003885.v122144 _ hφA w096076 w018247, w003885.v122144 _ w257781 hji hjl, div_eq_mul_inv]
  have w872332 : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * w693344 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (w693344 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, w003885.v678537 hPL, w003885.v678537 hPL,
      w003885.v678537 hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [w872332] at hle'
  have w613610 := (w451795 κ (hreg κ hκ)).1 w336326
  have w103759 := (w451795 φ (hreg φ hφ)).1 w018247
  have w173450 := (w451795 _ (hreg _ (w190862 l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := w003885.w499352 (hpos _ (div_ne_zero w613610 w103759)) (hpos _ w173450) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (w700477 w _ 1).1 hden hle'
  have hch := w003885.w335111 hPL w (𝒢.z.val ∘ u)
  refine ⟨u, w111295, w632629, ?_⟩
  rw [w390733, NNRat.cast_def]
  linarith

end w439130.w335420
