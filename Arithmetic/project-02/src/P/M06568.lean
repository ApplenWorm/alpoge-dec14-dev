import P.M69477

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w033008 : w031544 := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.w482450
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, w816711, -, w182488⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • w574403 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : v211053 Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : w169090 Ω (n • w574403 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : v211053 Ω F) ≤ w169090 Ω (n • w574403 Ω s) :=
    w916034 hC.w335429 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • w574403 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : v211053 Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.w211839 hC.w477299)
  have ho : ∀ j φ, y.v494659 j (φ / y.v901826 ^ (n * low s y)) ↔ y.v494659 (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [w877358.v494659]
    rw [y.w428718 h, y.w428718 (div_ne_zero h hp), y.w620740 hC.w633397 h hp,
      y.w674486 hC.w633397 (y.w211839 hC.w477299), y.w768506 hC.w477299, hE]
    omega
  have hr : ∀ φ ∈ w169090 Ω E, y.v494659 0 (φ / y.v901826 ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.w335429 Ω F _ _).1 h y)
  let μ₀ : w169090 Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.v901826 ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.v210575 hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ w169090 Ω E, μ φ = y.val (φ / y.v901826 ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : w169090 Ω E ⊓ LinearMap.ker μ = w169090 Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.v089108 hC (hr φ h1), ho] at h2
      refine (hC.w335429 Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.w335429 Ω F _ _).1 h1 x
    · intro h
      have h1 := w916034 hC.w335429 (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.v089108 hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.w335429 Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ w169090 Ω E, μ v ≠ 0
  · have hm := (w751682 hF ht hs0 y).v305283 (k.w453110 ht) (-n)
    have e : (fun b : w267866 L t => w553964 (v807956 s y b.1 ^ n)⁻¹) = fun b => -n * w553964 (v807956 s y b.1) :=
      funext fun b => by rw [w012748, w814998, neg_mul]
    have := ((k.w077591 L Ω t ht F _ _ μ (fun b => (v807956 s y b.1 ^ n)⁻¹)
      ((k.w246212.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (w816711 b))).2 (e ▸ hm.1)).1 fun b v w573381 => by
        rw [hμ' v w573381, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (w816711 b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle w573381)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v w573381 => by_contra fun h' => h ⟨v, w573381, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) w182488
    linarith

end w439130.w893729.Inter
