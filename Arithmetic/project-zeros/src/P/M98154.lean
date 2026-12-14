module

public import P.M41141
public import P.M80661
import P.M80052
import P.M01645
import P.M90789
import P.M79874
import P.M90316
import P.M73837
import P.M10674
import P.M78908

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.w983857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.v795985 w920300.w590948

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def w653389 (m k : ℕ) (f : ℝ → ℕ) : w228079 m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def w952896 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : w228079 m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def w534667 (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : w228079 m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem w389486 : (ϖ • w683893 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = w534667 m ϖ f := by
  funext i j μ
  simp only [w534667, w683893, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold w920300.v795985.v777704
  by_cases h : j < f μ <;> simp [h]

private theorem w135194 (hf : w533285 p n ϖ f) : w192414 n (w653389 m k f) :=
  w506690 hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := w343356 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem w244390 (hf : w533285 p n ϖ f) : w192414 n (w952896 m k ϖ f) :=
  w506690 hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := w343356 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem w182606 (hf : w533285 p n ϖ f) : w192414 n (w534667 m ϖ f) :=
  w506690 hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem w113265 : w518834 p (w653389 m k f) := by
  intro i j μ _
  simp only [w653389, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem w493834 : w518834 p (w952896 m k ϖ f) := by
  intro i j μ _
  simp only [w952896, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem w731972 (i : Fin m) (l : ℕ) (μ : ℝ) :
    w653389 m k f i.castSucc l μ ≤ w653389 m k f i.succ l μ + μ.toNNReal := by
  simp only [w653389, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem w576904 (hf : w533285 p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    w534667 m ϖ f i.castSucc l μ ≤ w534667 m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [w534667, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := w343356 hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def w140923 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : w228079 m :=
  if v = OnePoint.infty then w653389 m k f else w534667 m ϖ f

open Classical in
private def w561586 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : w228079 m :=
  if v = OnePoint.infty then w952896 m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : v617641 :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem w114853 (v : OnePoint (ZMod p)) : (lift p v).v500975 p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, v617641.v500975]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem w179404 : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem w445911 : w406324 (0 : W.M.F) := ⟨∅, w357961.w080701.v887503.w918122 _⟩

private theorem w109106 {Z : w131897 → Fin (m + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (v : ℤ) :
    w085783 S n (0 : w228079 m) Z v = 0 := by
  unfold w085783
  have h0 : (0 : w228079 m) = (0 : ℝ≥0) • (0 : w228079 m) := (_root_.zero_smul ℝ≥0 (0 : w228079 m)).symm
  rw [h0, w883580.Cone.w273869 S (fun _ => w874514 _) 0 (w920300.w047857.w137077.w954222 w512847 _), w903466.v720974]

private theorem w967341 (hf : w533285 p n ϖ f) :
    (ϖ • w683893 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = w653389 m k f + w952896 m k ϖ f := by
  funext i j μ
  simp only [w683893, Pi.smul_apply, Pi.add_apply, w653389, w952896]
  simp only [w920300.v795985.v777704, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := w343356 hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem w544110 : (-2 : ZMod p) ≠ -1 := fun h =>
  w179404 (by push_cast; exact h.symm)

private theorem w911389 (hf : w533285 p n ϖ f) {Z : w131897 → Fin (m + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    ∀ v ∈ w592841 p, (w497057 S n (w140923 m k ϖ f v) Z (lift p v) ⊞₂ w497057 S n (w561586 m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = w741632 S n (ϖ • w683893 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • w683893 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • w683893 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v w573381
  rw [w389486]
  simp only [w592841, Finset.mem_insert, Finset.mem_singleton] at w573381
  rcases w573381 with rfl | rfl | rfl
  · have hne1 : v617641.v500975 p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have w186528 : v617641.v500975 p (some (-1)) ≠ v617641.v500975 p none := hne1
    have hne2 : v617641.v500975 p (some (-1)) ≠ v617641.v500975 p (some (-2)) := fun h =>
      w179404 (Option.some_injective _ h)
    have hl : lift p (v617641.v500975 p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, v617641.v500975]
      push_cast
      rw [if_pos rfl]
    rw [show w140923 m k ϖ f (v617641.v500975 p (some (-1))) = w534667 m ϖ f from if_neg hne1,
      show w561586 m k ϖ f (v617641.v500975 p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [w741632, if_neg w186528, if_neg hne2, w497057, w109106 S w512847, w903466.w360789]
  · have hne1 : v617641.v500975 p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have w186528 : v617641.v500975 p (some (-2)) ≠ v617641.v500975 p none := hne1
    have hl : lift p (v617641.v500975 p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, v617641.v500975]
      push_cast
      rw [if_neg w544110, if_pos rfl]
    rw [show w140923 m k ϖ f (v617641.v500975 p (some (-2))) = w534667 m ϖ f from if_neg hne1,
      show w561586 m k ϖ f (v617641.v500975 p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [w741632, if_neg w186528, w497057, w109106 S w512847, w903466.w360789, ite_true]
  · rw [show w140923 m k ϖ f (v617641.v500975 p none) = w653389 m k f from if_pos rfl,
      show w561586 m k ϖ f (v617641.v500975 p none) = w952896 m k ϖ f from if_pos rfl,
      show lift p (v617641.v500975 p none) = none from rfl]
    simp only [w741632, w497057, w903466.w360789]
    rw [w967341 hf]
    unfold w541456
    exact (w883580.Cone.w422331 S (fun α => w135194 hf _) (fun α => w244390 hf _) w512847).symm

private theorem v705769 (hf : w533285 p n ϖ f) (w062960 : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (w883580.v036057 p (w534667 m ϖ f i j) μ : ℝ) * (w883580.v036057 p (w313887 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (w883580.v036057 p (w534667 m ϖ f i j) μ : ℝ) * (w883580.v036057 p (w313887 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (w883580.v036057 p (w653389 m k f i j) μ : ℝ) * (w883580.v036057 p (w313887 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (w883580.v036057 p ((w952896 m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (w883580.v036057 p (w313887 r m k f i j) μ : ℝ))
    - 2 * ∑ i, w920300.w047857.w687699 m i * ∑ j ∈ Finset.range n,
        (w883580.v036057 p (w313887 r m k f i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (w883580.v036057 p (w313887 r m k f i j) μ : ℝ) * (w883580.v036057 p (w313887 r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (w666810 m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [w534667, w653389, w952896, w313887, Function.comp_apply, Fin.val_rev, w920300.w047857.w687699]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := w343356       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

private theorem v537254 (hW : w883580.w356041) (hf : w533285 p n ϖ f) (w062960 : m + k = r) :
    w183652 p n (w534667 m ϖ f) (w313887 r m k f) + w183652 p n (w534667 m ϖ f) (w313887 r m k f) +
      w183652 p n (w653389 m k f) (w313887 r m k f) + w362081 p n (w952896 m k ϖ f) (w313887 r m k f) - w852782 p n (w313887 r m k f) =
      ϖ * w183652 p n (w313887 r m k f) (w313887 r m k f) := by
  have hP : w192414 n (w313887 r m k f) := w510778 hf
  have w509380 : w192414 n (w952896 m k ϖ f ∘ Fin.rev) := fun i => w244390 hf _
  rw [w605790, w971665 (w182606 hf) hP, w971665 (w135194 hf) hP, w971665 w509380 hP,
    w289728 hW hP, w971665 hP hP]
  exact w122849 (w550313 (w182606 hf) hP) (w550313 (w135194 hf) hP) (w550313 w509380 hP)
    (w840288 hW hP) (w550313 hP hP) _ (v705769 hf w062960)

theorem w556301 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f)
    (w062960 : m + k = r) {Z : w131897 → Fin (m + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w183652 p n (w313887 r m k f) (w313887 r m k f) ≤ w530770 (v475459 S n ϖ m k f Z) (w085783 S n (w313887 r m k f) Z 0) := by
  classical
  have w790002 : w192414 n (w313887 r m k f) := w510778 hf
  have hy : ∀ v : OnePoint (ZMod p), w192414 n (w140923 m k ϖ f v) := by
    intro v
    by_cases w573381 : v = OnePoint.infty
    · rw [w140923, if_pos w573381]; exact w135194 hf
    · rw [w140923, if_neg w573381]; exact w182606 hf
  have hy₀ : ∀ v : OnePoint (ZMod p), w192414 n (w561586 m k ϖ f v) := by
    intro v
    by_cases w573381 : v = OnePoint.infty
    · rw [w561586, if_pos w573381]; exact w244390 hf
    · rw [w561586, if_neg w573381]; exact w874514
  have w516450 : ∀ v : OnePoint (ZMod p), w518834 p (w561586 m k ϖ f v) := by
    intro v
    by_cases w573381 : v = OnePoint.infty
    · rw [w561586, if_pos w573381]; exact w493834
    · rw [w561586, if_neg w573381]; exact fun _ _ _ _ => le_rfl
  have w328243 : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', w313887 r m k f i' l' μ ≠ 0) →
      w140923 m k ϖ f v i.castSucc l μ ≤ w140923 m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases w573381 : v = OnePoint.infty
    · rw [w140923, if_pos w573381]; exact w731972 i l μ
    · rw [w140923, if_neg w573381]; exact w576904 hf i l μ
  have w649686 : ∀ v : OnePoint (ZMod p), lift p v = none → w518834 p (w140923 m k ϖ f v) := fun v w573381 => by
    have : v = OnePoint.infty := by rw [← w114853 v, w573381]; rfl
    subst this
    rw [w140923, if_pos rfl]
    exact w113265
  have key := w843151 S hW hn w512847 w790002 w538664 (w592841 p) (w140923 m k ϖ f) (w561586 m k ϖ f) hy hy₀
    w516450 w328243 (lift p) (lift p) w114853 w114853 w649686 (fun _ => (0 : W.M.F)) (fun _ => w445911) (some 0)
  have w833458 := w357961.w080701.w996528 (C := w592841 p) (w911389 S (k := k) hf w512847) (v617641.v500975 p (some 0))
  have hsum : ∑ v ∈ w592841 p, (w183652 p n (w140923 m k ϖ f v) (w313887 r m k f) + w362081 p n (w561586 m k ϖ f v) (w313887 r m k f))
      - w852782 p n (w313887 r m k f) = ϖ * w183652 p n (w313887 r m k f) (w313887 r m k f) := by
    have hne1 : v617641.v500975 p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : v617641.v500975 p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have w953529 : v617641.v500975 p (some (-1)) ≠ v617641.v500975 p (some (-2)) := fun h =>
      w179404 (Option.some_injective _ h)
    have hN : w592841 p = {v617641.v500975 p (some (-1)), v617641.v500975 p (some (-2)), v617641.v500975 p none} := by
      ext x; simp [w592841]
    have h1 : v617641.v500975 p (some (-1)) ∉ ({v617641.v500975 p (some (-2)), v617641.v500975 p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨w953529, hne1⟩
    have h2 : v617641.v500975 p (some (-2)) ∉ ({v617641.v500975 p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show w140923 m k ϖ f (v617641.v500975 p (some (-1))) = w534667 m ϖ f from if_neg hne1,
      show w561586 m k ϖ f (v617641.v500975 p (some (-1))) = 0 from if_neg hne1,
      show w140923 m k ϖ f (v617641.v500975 p (some (-2))) = w534667 m ϖ f from if_neg hne2,
      show w561586 m k ϖ f (v617641.v500975 p (some (-2))) = 0 from if_neg hne2,
      show w140923 m k ϖ f (v617641.v500975 p none) = w653389 m k f from if_pos rfl,
      show w561586 m k ϖ f (v617641.v500975 p none) = w952896 m k ϖ f from if_pos rfl, w815863]
    have := v537254 hW hf w062960
    linarith
  rw [hsum] at key
  have w010919 : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold v475459
  rw [w903466.w126598, ← w833458, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ w010919]
  calc w183652 p n (w313887 r m k f) (w313887 r m k f) * ϖ = ϖ * w183652 p n (w313887 r m k f) (w313887 r m k f) := mul_comm _ _
    _ ≤ _ := key

end w920300.v795985.w983857
