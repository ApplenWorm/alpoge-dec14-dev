module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace w439130.w364882.w018898

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def v973109 (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem w748008 (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : v973109 S y c = y c := by
  simp [v973109]

omit [Fintype C] in
theorem w962954 (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    v973109 S y c = 0 := by
  simp [v973109, hc]

def w810265 {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem w657073 {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ v973109 S y = w810265 M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, w810265, submatrix_apply, id]
  calc ∑ c, M r c * v973109 S y c = ∑ c ∈ S, M r c * v973109 S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [w962954 S y hc]).symm
    _ = ∑ c : S, M r c * v973109 S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [w748008]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem v067215 (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have w713276 : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card w713276
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem w131308 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = w810265 M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, w515705, w713276⟩ := hj
  set a' := Function.update a j 0 with w178485
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => w713276 ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at w515705 ⊢
    exact hS a' ha' w515705
  · have w855606 : v973109 S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [v973109, hc]
      · simp [v973109, hc, ha' c hc]
    rw [← w657073, w855606, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, w515705]

omit [Fintype R] [Fintype C] in
theorem w789800 (S : Finset C) {j : C} (hj : j ∈ S) :
    v973109 S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [v973109, hc]
    · simp [v973109, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [v973109, hc, hcj]

omit [Fintype R] in
theorem w435654 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = w810265 M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← w657073, w789800 S hj]
  · exact w131308 hS (hmax j hj)

def v376252 (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (w810265 M S)ᵀ * w810265 M S

theorem w939349 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (v376252 M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, w451763⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have w595624 : w810265 M S *ᵥ y = 0 := by
    have h2 : (w810265 M S *ᵥ y) ⬝ᵥ (w810265 M S *ᵥ y) = 0 := by
      calc (w810265 M S *ᵥ y) ⬝ᵥ (w810265 M S *ᵥ y) = y ⬝ᵥ ((w810265 M S)ᵀ *ᵥ (w810265 M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (w810265 M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (v376252 M S *ᵥ y) := by rw [v376252, mulVec_mulVec]
        _ = 0 := by rw [w451763, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (v973109 S y) (fun c hc => w962954 S y hc)
    (by rw [w657073]; exact w595624)
  funext c
  simpa [w748008] using congrFun h3 c

def v479796 (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (v376252 M S).det • Pi.single j 1 -
    v973109 S ((v376252 M S).adjugate *ᵥ ((w810265 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem v223661 {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = w810265 M S *ᵥ w) : M *ᵥ v479796 M S j = 0 := by
  have h : e • (M *ᵥ v479796 M S j) = 0 := by
    calc e • (M *ᵥ v479796 M S j)
        = (v376252 M S).det • (e • (M *ᵥ Pi.single j 1)) - w810265 M S *ᵥ ((v376252 M S).adjugate *ᵥ
            ((w810265 M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [v479796, mulVec_sub, mulVec_smul, w657073, smul_sub]
          rw [smul_comm]
      _ = (v376252 M S).det • (w810265 M S *ᵥ w) - w810265 M S *ᵥ (((v376252 M S).adjugate * v376252 M S) *ᵥ
          w) := by
          rw [hw, v376252, mulVec_mulVec w (w810265 M S)ᵀ (w810265 M S),
            mulVec_mulVec w ((w810265 M S)ᵀ * w810265 M S).adjugate ((w810265 M S)ᵀ * w810265 M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem w236424 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((v376252 M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (v479796 M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (v376252 M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (v479796 M S j c : Λ) with w198322
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have w652731 : ∀ j, (v479796 M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [v479796, Pi.sub_apply, Pi.smul_apply, w962954 _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [w198322, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w652731, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have w967500 : M.map f *ᵥ y = 0 := by
    have w573381 : ∀ j, M.map f *ᵥ (fun c => (v479796 M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (v479796 M S j) r
      obtain ⟨e, he, w, hw⟩ := w435654 hS hmax j
      rw [v223661 he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [w198322, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, w573381]
  have hyS : y = v973109 S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [v973109, hc]
    · rw [hoff c hc, w962954 _ _ hc]
  have hP : w810265 (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← w657073, ← hyS, w967500]
  have hG : (v376252 M S).map f = (w810265 (M.map f) S)ᵀ * w810265 (M.map f) S := by
    rw [v376252, Matrix.map_mul, transpose_map]; rfl
  have w557112 : ((v376252 M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((v376252 M S).map f).adjugate *ᵥ (((v376252 M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, w557112, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [v973109]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (v479796 M S j c : Λ) := by
    rw [← sub_eq_zero, ← w198322]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem w029715 {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem w729479 {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(v376252 M S).det| ≤ bound R C H ∧ ∀ j c, |v479796 M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have w722820 : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have w156420 : ∀ i j, |v376252 M S i j| ≤ Y := by
    intro i j
    have := w029715 (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [v376252, mul_apply, transpose_apply, w810265, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have w671926 : 0 ≤ A := by positivity
  have w557112 : |(v376252 M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) w156420
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(v376252 M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(v376252 M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact w156420 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((w810265 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := w029715 (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, w810265, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((v376252 M S).adjugate *ᵥ ((w810265 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using w029715 _ _ (fun k => hadj c k) (fun k => hq j k)
  have w855606 : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |v973109 S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [v973109, hc] using hy ⟨c, hc⟩
    · rw [w962954 _ _ hc, abs_zero]; positivity
  have w652731 : ∀ j c, |v479796 M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [v479796, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(v376252 M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((v376252 M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (w855606 _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have w036682 : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg w671926 (sub_nonneg.mpr w722820)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ w722820 (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨w557112.trans (by linarith), fun j c => (w652731 j c).trans w036682⟩

omit [DecidableEq C] in
theorem w453376 (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := v067215 M
  obtain ⟨hd, w573381⟩ := w729479 hM S
  refine ⟨(v376252 M S).det, v479796 M S, w939349 hS, hd, w573381, fun j => ?_,
    fun Λ _ hu x hx => w236424 hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := w435654 hS hmax j
  exact v223661 he hw


end w439130.w364882.w018898
