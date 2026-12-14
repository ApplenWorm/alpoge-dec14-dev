import P.M96061
import P.M83695

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module

namespace w439130.w733592.w726078

private theorem w569699 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} (Δ : w546665 Y) (P : w351061.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem w533058 {F : Type} [Field F] [NumberField F] (z : v294081 K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : v687809 Δ P ι m f u y i ∈ z.A) (w094685 : w (z.val (v687809 Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (w513829 : ι (P.w965591 u) ∈ z.A) (w632629 : ι (P.w965591 u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.w965591 u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = v687809 Δ P ι m f u y i * y ^ m * ι (P.w965591 u) ^ (m * Δ.level) := by
    simp only [v687809, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← v855644 z hfi, key, v939105 z (mul_mem hq (pow_mem hy m)) (pow_mem w513829 _),
    v939105 z hq (pow_mem hy m), v855644 z hy, v855644 z w513829, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.w965591 u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (v687809 Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.w965591 u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.w965591 u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right w094685 h0
    _ = _ := by ring

open Classical in
theorem w157998 {F : Type} [Field F] [NumberField F] [Algebra k F] (z : v294081 K F) (w : FinitePlace F)
    (c : w838412 Δ P) (u : Fin P.n → P.K) (hc : v225906 Δ P c) (hu : v761929 Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ w489452 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ w637107 Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (w029106 : z.val (f 0) ≠ 0)
    (w513829 : ι (P.w965591 u) ∈ z.A) (hJ' : (ι (P.w965591 u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, w927846 Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.w965591 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.w388305 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := v142292 w
  have w587115 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have w128625 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have w632629 : ι (P.w965591 u) ≠ 0 := (map_ne_zero ι).2 (w238471 Δ P hc hu)
  have w976717 : 0 < w (z.val (ι (P.w965591 u))) := FinitePlace.pos_iff.2 (v422543 z w513829 hJ' w632629)
  have hL : Δ.level ≠ 0 := Δ.w124439.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w136883 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.w965591 u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.w965591 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.w388305 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := w569699 w (fun i => z.val (f i)) hL w029106 (mul_pos (pow_pos w976717 m) (pow_pos w128625 m)).le h
    rw [Real.log_mul (pow_pos w976717 m).ne' (pow_pos w128625 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have w935347 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.w965591 u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.w388305 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.w965591 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.w388305 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := w569699 w (fun i => z.val (f i)) hL w029106 (pow_pos w976717 m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ w442108 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [w489452, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ w106818 Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [w637107, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [v761929] at hu
  | unit u' =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.w965591 u' ≠ 0 from hc)
      rw [w351061.Pair.w965591]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, w350689⟩ := hA' (ι (u' i)) (by simp [w442108])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [w442108])
      have w713276 : z.val (ι (u' i)) ≠ 0 := v422543 z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [v122144 z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 w713276)] at hb1
      exact le_antisymm w350689 hb1
    refine w935347 (fun i => ?_) ?_
    · have hq := hA' (v687809 Δ P ι m f u' 1 i) (by simp [w442108])
      refine (w533058 Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) w513829 w632629).trans ?_
      rw [v511997, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [w106818])
    have w984379 := w517797 w hx1
    refine w136883 fun i => ?_
    have hq := hA' (v687809 Δ P ι m f u' (x ^ Δ.level) i) (by simp [w442108])
    refine (w533058 Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      w513829 w632629).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) w984379 _
    rw [v855644 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg w976717.le _) _)
  | eqn u' x j b l =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, w675820⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [w106818])
    have w055743 : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := v422543 z (hx b) (hx' b) w055743
    have w227372 : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have w960514 : ∀ l', z.val (w927846 Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (w597597 z hk Y.x hx (Δ.eqn j l')).2
    have w089417 : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [w442108])).2
      rwa [v834441 z (hx i) (hx b) (hx' b), map_div₀, div_le_one w227372] at h
    have w214472 : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← w960514, ← w960514]
      have hq := hA' (w927846 Δ j l' / w927846 Δ j l) (by simp [w442108])
      have e : w927846 Δ j l' = w927846 Δ j l' / w927846 Δ j l * w927846 Δ j l := (div_mul_cancel₀ _ w675820).symm
      calc w (z.val (w927846 Δ j l')) = w (z.val (w927846 Δ j l' / w927846 Δ j l * w927846 Δ j l)) := by rw [← e]
        _ = w (z.val (w927846 Δ j l' / w927846 Δ j l)) * w (z.val (w927846 Δ j l)) := by
          rw [v939105 z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (w927846 Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (w927846 Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / w927846 Δ j l) (by simp [w442108])
      have ha' := hA' (w927846 Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [w442108])
      have w728137 : x * Y.x b ^ Δ.deg j / w927846 Δ j l * (w927846 Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (w927846 Δ j l)]
        exact div_self (mul_ne_zero w675820 (mul_ne_zero hx0 (pow_ne_zero _ w055743)))
      have hw := congrArg w (congrArg z.val w728137)
      rw [v939105 z ha.1 ha'.1, map_mul, v511997, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / w927846 Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / w927846 Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / w927846 Δ j l * w927846 Δ j l :=
        (div_mul_cancel₀ _ w675820).symm
      have he := congrArg w (congrArg z.val e)
      rw [v939105 z hxA (pow_mem (hx b) _), v855644 z (hx b), v939105 z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have w502249 : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [w427319 Δ (fun i => z.val (Y.x i)) w j b l w089417 w214472, ← w960514, ← hX,
        mul_div_assoc, div_self (pow_pos w227372 _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.w965591 u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (v687809 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [w442108])
      have h := w533058 Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) w513829 w632629
      rwa [v855644 z hxA, map_pow, pow_mul] at h
    by_cases w373821 : Δ.w388305 (fun i => z.val (Y.x i)) w
    · refine w935347 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg w976717.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [w373821, ↓reduceIte]
        split_ifs <;> linarith
    · have w683248 := w343457 Δ (fun i => z.val (Y.x i)) w j w373821 (w502249 ▸ hx1)
      rw [w502249] at w683248
      refine w136883 fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.w965591 u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) w683248 m)
            (pow_nonneg (pow_nonneg w976717.le _) _)
        _ = _ := by ring

end w439130.w733592.w726078
