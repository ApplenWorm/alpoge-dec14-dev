import P.M83199
import P.M87403

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w439130.w705092.w151119.w824449
open w541206 w564000

theorem w910590 {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => h a
  · exact one_pos

theorem w142139 {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (hy : y ≠ 0) :
    Height.logHeight y = ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hI : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  have hF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (w910590 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF]
  simp [Real.log_pow]

theorem w320726 {K : Type} [Field K] [NumberField K] (D : K) (hD : D ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v D) + ∑ᶠ v : FinitePlace K, Real.log (v D) = 0 := by
  have h := NumberField.prod_abs_eq_one hD
  have hI : ∀ v : InfinitePlace K, 0 < v D := fun v => v.pos_iff.mpr hD
  have hF : ∀ v : FinitePlace K, 0 < v D := fun v => FinitePlace.pos_iff.mpr hD
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (w910590 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF, Real.log_one] at this
  simpa [Real.log_pow] using this

theorem w045523 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) (n : ℤ) :
    f n ≤ 1 := by
  have w083233 : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hf _ _).trans (max_le ih (by simp))
  rcases n with k | k
  · simpa using w083233 k
  · rw [Int.cast_negSucc, map_neg_eq_map]
    exact w083233 _

def w839741 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) : Subring K where
  carrier := {t | f t ≤ 1}
  mul_mem' {a b} ha hb := by
    change f a ≤ 1 at ha
    change f b ≤ 1 at hb
    change f (a * b) ≤ 1
    rw [map_mul]
    calc f a * f b ≤ 1 * 1 := mul_le_mul ha hb (f.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hf a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem w157021 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 K) (hG : ∀ m, f (G.coeff m) ≤ 1) : f (v080867 Δ G) ≤ 1 := by
  change v080867 Δ G ∈ w839741 f hf
  unfold v080867
  induction Δ using MvPolynomial.induction_on with
  | C n => simpa using w045523 f hf n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hG i)

theorem w319597 {K L : Type} [Field K] [Field L] (φ : K →+* L) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : w042895 K) : v080867 Δ (map φ G) = φ (v080867 Δ G) := by
  unfold v080867
  induction Δ using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, hp, coeff_map, map_mul]

theorem w292349 {K L : Type} [Field K] [Field L] (φ : K →+* L) (G : w042895 K)
    (hs : w209013 G) : w209013 (map φ G) := by
  intro M _ ρ x h0 h1
  refine hs M (ρ.comp φ) x ?_ fun i => ?_
  · rwa [eval₂_map] at h0
  · have := h1 i
    rwa [pderiv_map, eval₂_map] at this

theorem w018959 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : w042895 K) (hG : G ≠ 0) :
    ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) := by
  obtain ⟨m, hm, hmax⟩ := G.support.exists_max_image (fun m => f (G.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨m, hm, fun m' => ?_⟩
  by_cases h : m' ∈ G.support
  · exact hmax m' h
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact f.nonneg _

theorem w553834 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : w042895 K) (m : G.support)
    (hm : ∀ m', f (G.coeff m') ≤ f (G.coeff m)) : (⨆ m' : G.support, f (G.coeff m')) = f (G.coeff m) :=
  haveI : Nonempty G.support := ⟨m⟩
  le_antisymm (ciSup_le fun m' => hm m') (le_ciSup (f := fun m' : G.support => f (G.coeff m'))
    (Set.finite_range _).bddAbove m)

theorem w162216 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ v746865.v834982 E {w₁}) (h₂ : v ∈ v746865.v834982 E {w₂}) :
    w₁ = w₂ := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨w188269, hu₂, e₂⟩ := h₂
  rw [Set.mem_singleton_iff] at hu₁ hu₂
  subst hu₁ hu₂
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (e₁.symm.trans e₂))

theorem w973908 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun w : FinitePlace F => ∑ᶠ v ∈ v746865.v834982 E {w}, f v).Finite := by
  refine (hf.biUnion fun v _ => Set.Subsingleton.finite (s := {w : FinitePlace F | v ∈ v746865.v834982 E {w}})
    fun w₁ h₁ w₂ h₂ => w162216 h₁ h₂).subset ?_
  intro w hw
  by_contra h
  exact hw (finsum_mem_eq_zero_of_forall_eq_zero fun v w573381 => by_contra fun w713276 => h (Set.mem_biUnion w713276 w573381))

theorem w203477 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w623581 : v746865.w920195) (q b : FinitePlace E → ℝ) (hq : (Function.support q).Finite)
    (hbs : (Function.support b).Finite) (D : FinitePlace F → F) (hD : ∀ w, D w ≠ 0) (w348618 : ∀ w : FinitePlace F, w (D w) ≤ 1)
    (hS2 : {w : FinitePlace F | w (D w) < 1}.Finite)
    (hb : ∀ w v, v ∈ v746865.v834982 E {w} → b v = -Real.log (v (algebraMap F E (D w))))
    (w094685 : ∀ w v, v ∈ v746865.v834982 E {w} → q v ≤ -Real.log (v (algebraMap F E (D w))) / 2)
    (w423175 : ∀ w v, v ∈ v746865.v834982 E {w} → (∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ᶠ v, q v + finrank F E * (1 + ε) * w563039 {w : FinitePlace F | w (D w) < 1} ≤ (1 + ε) * ∑ᶠ v, b v := by
  classical
  set w649985 := {w : FinitePlace F | w (D w) < 1}
  set K : ℝ := (finrank F E : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have w546687 : ∀ w : FinitePlace F, (v746865.v834982 E {w}).Finite := fun w =>
    (w623581.2.2.1 F E).2.1 {w} (Set.finite_singleton w)
  have hA : ∀ w : FinitePlace F, ∑ᶠ v ∈ v746865.v834982 E {w}, q v ≤
      (if ∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t then 0 else K * (-Real.log (w (D w))) / 2) := by
    intro w
    split_ifs with hs
    · rw [finsum_mem_eq_finite_toFinset_sum _ (w546687 w)]
      exact Finset.sum_nonpos fun v w573381 => w423175 w v ((w546687 w).mem_toFinset.mp w573381) hs
    · calc ∑ᶠ v ∈ v746865.v834982 E {w}, q v
            ≤ ∑ᶠ v ∈ v746865.v834982 E {w}, -Real.log (v (algebraMap F E (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (w546687 w), finsum_mem_eq_finite_toFinset_sum _ (w546687 w)]
            exact Finset.sum_le_sum fun v w573381 => w094685 w v ((w546687 w).mem_toFinset.mp w573381)
        _ = K * (-Real.log (w (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (w546687 w), ← Finset.sum_div, Finset.sum_neg_distrib,
              ← finsum_mem_eq_finite_toFinset_sum _ (w546687 w), w418744]
            ring
  have hB : ∀ w : FinitePlace F, ∑ᶠ v ∈ v746865.v834982 E {w}, b v = K * (-Real.log (w (D w))) := by
    intro w
    rw [finsum_mem_congr rfl fun v w573381 => hb w v w573381, finsum_mem_eq_finite_toFinset_sum _ (w546687 w),
      Finset.sum_neg_distrib, ← finsum_mem_eq_finite_toFinset_sum _ (w546687 w), w418744]
    ring
  have hP : w563039 w649985 = ∑ᶠ w, w649985.indicator (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w :=
    finsum_mem_def _ _
  have hIs : (Function.support fun w => w649985.indicator
      (fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w).Finite :=
    hS2.subset fun w hw => by_contra fun h => hw (Set.indicator_of_notMem h _)
  have w313712 : ∀ w, w ∉ w649985 → w (D w) = 1 := fun w hw => le_antisymm (w348618 w) (not_lt.mp hw)
  rw [w473915 (F := F) w623581 q hq, w473915 (F := F) w623581 b hbs, finsum_congr hB, hP, mul_finsum,
    mul_finsum, ← finsum_add_distrib (w973908 (F := F) q hq)]
  · refine finsum_le_finsum ?_ ?_ fun w => ?_
    · refine ((w973908 (F := F) q hq).union hIs).subset ?_
      intro w hw
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      simp [h.1, h.2] at hw
    · refine hS2.subset fun w hw => ?_
      by_contra h
      simp [w313712 w h] at hw
    · have hL : 0 ≤ -Real.log (w (D w)) := neg_nonneg.mpr (Real.log_nonpos (w.1.nonneg _) (w348618 w))
      by_cases hw : w ∈ w649985
      · rw [Set.indicator_of_mem hw]
        have hn := w815677 w (D w) (hD w) hw
        refine (add_le_add_left (hA w) _).trans ?_
        split_ifs with hs
        · nlinarith [mul_nonneg hK hε]
        · push Not at hs
          obtain ⟨s, t, hs1, w038255, hst⟩ := hs
          have hs0 : s ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have w846707 : t ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have h2 := w384006 w s t hs0 w846707 hs1 w038255
          rw [← hst] at h2
          nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hL, mul_nonneg hK hL]
      · rw [Set.indicator_of_notMem hw, w313712 w hw, Real.log_one, neg_zero, mul_zero, mul_zero, mul_zero, add_zero]
        refine (hA w).trans ?_
        rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
        intro s t hs ht hst
        have := w313712 w hw
        rw [hst, map_mul] at this
        have h0 : (0 : ℝ) ≤ w s := w.1.nonneg s
        nlinarith [mul_le_mul_of_nonneg_left ht.le h0]
  · exact hIs.subset (Function.support_mul_subset_right _ _)

theorem w472103 {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K)
    (hy : y ≠ 0) : (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (y i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨j⟩
  have hfin : (⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport fun v : FinitePlace K => v (y i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hfin.subset fun v w573381 => ?_
  by_contra h
  have key : ∀ i, y i ≠ 0 → v (y i) = 1 := fun i hi => by
    by_contra w713276
    exact h (Set.mem_biUnion hi w713276)
  have h1 : (⨆ i, v (y i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) ((key j hj).symm.le.trans
      (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j))
    by_cases hi : y i = 0
    · simp [hi]
    · exact (key i hi).le
  exact w573381 (by simp [h1])

theorem w155355 {M P A V C : ℝ} (k N : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A) (hV : 0 < V)
    (h : (M ^ k * P / A) ^ 2 * (A ^ N * V) ≤ C) :
    k * Real.log M + Real.log P - Real.log A ≤ (-(N * Real.log A + Real.log V) + Real.log C) / 2 := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hV.ne',
    Real.log_pow, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  push_cast at this
  linarith

theorem w466648 {M P A : ℝ} (k : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A)
    (h : M ^ k * P / A ≤ 1) : k * Real.log M + Real.log P - Real.log A ≤ 0 := by
  have := Real.log_nonpos (by positivity) h
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  linarith

theorem w297413 {F : Type} [Field F] [NumberField F] (w623581 : v746865.w920195)
    {A B : Set (FinitePlace F)} (hA : A.Finite) (hB : B.Finite) : w563039 (A ∪ B) ≤ w563039 A + w563039 B := by
  have h := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    hA hB
  have h0 := (w623581.1 F (A ∩ B) A).1
  unfold w563039 at h0 ⊢
  linarith

theorem w776535 (w801816 w886201 L s w222901 ε w435135 d : ℝ) (w122007 : 0 ≤ w886201) (a1 : ε * (w801816 * L) ≤ w801816 * L)
    (a2 : ε * w222901 ≤ w222901) (a3 : w801816 * L ≤ w886201 * (7 / 10)) (w560602 : w886201 * L ≤ w886201 * (7 / 10)) (w040100 : w435135 ≤ d)
    (w619423 : d ≤ w886201 / 4) (w261042 : w222901 ≤ s) :
    w801816 * L / 2 + ε * (w801816 * L) + w435135 + w886201 * L / 2 + w222901 + ε * w222901 ≤ 2 * w886201 + 2 * s := by
  linarith

theorem w230112 (δ : ℕ) (hδ : 3 ≤ δ) (ε : ℝ) (w316566 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
    (1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2 +
      (1 + ε) * Real.log s ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by
  have w174466 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hL : Real.log (2 ^ (3 * δ) ^ 5 : ℝ) = ((3 * (δ : ℝ)) ^ 5) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hC : Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) =
      2 * Real.log (10 ^ 4 * (δ : ℝ)) + (3 * (δ : ℝ)) ^ 7 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have w667311 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w261042 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w689201 : 0 ≤ Real.log s := Real.log_nonneg hs
  have w040100 : Real.log (10 ^ 4 * (δ : ℝ)) ≤ 10 ^ 4 * δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hu : (9 : ℝ) ≤ 3 * δ := by linarith
  have w911930 : (9 : ℝ) ^ 6 ≤ (3 * (δ : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have w161841 : (3 * (δ : ℝ)) ^ 5 ≤ (3 * (δ : ℝ)) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w619423 : 10 ^ 4 * (δ : ℝ) ≤ (3 * (δ : ℝ)) ^ 7 / 4 := by
    have h7 : (3 * (δ : ℝ)) ^ 7 = (3 * (δ : ℝ)) ^ 6 * (3 * δ) := by ring
    rw [h7]
    nlinarith
  rw [hL, hC]
  have w729210 : 0 ≤ (3 * (δ : ℝ)) ^ 5 := by positivity
  have w122007 : 0 ≤ (3 * (δ : ℝ)) ^ 7 := by positivity
  clear hL hC w911930
  generalize (3 * (δ : ℝ)) ^ 5 = w801816 at *
  generalize (3 * (δ : ℝ)) ^ 7 = w886201 at *
  have a1 : ε * (w801816 * Real.log 2) ≤ w801816 * Real.log 2 := by
    nlinarith [mul_nonneg w729210 w746835.le]
  have a2 : ε * Real.log s ≤ Real.log s := by nlinarith
  have a3 : w801816 * Real.log 2 ≤ w886201 * (7 / 10) := by nlinarith [mul_le_mul_of_nonneg_right w161841 w746835.le]
  have w560602 : w886201 * Real.log 2 ≤ w886201 * (7 / 10) := mul_le_mul_of_nonneg_left w667311.le (by positivity)
  have e : (1 / 2 + ε) * (w801816 * Real.log 2) + (2 * Real.log (10 ^ 4 * (δ : ℝ)) + w886201 * Real.log 2) / 2 +
      (1 + ε) * Real.log s = w801816 * Real.log 2 / 2 + ε * (w801816 * Real.log 2) + Real.log (10 ^ 4 * (δ : ℝ)) +
      w886201 * Real.log 2 / 2 + Real.log s + ε * Real.log s := by ring
  rw [e]
  exact w776535 w801816 w886201 (Real.log 2) s (Real.log s) ε _ _ w122007 a1 a2 a3 w560602 w040100 w619423 w261042

theorem w575994 (δ r : ℕ) (hδ : 3 ≤ δ) (ε B : ℝ) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s)
    (hx hg ld w506766 : ℝ) (w760782 : 0 ≤ ld) (w121203 : 0 ≤ w506766) (w966196 : w506766 ≤ r)
    (h1 : ((δ : ℝ) - 3) * hx + hg ≤ (1 + ε) * (3 * ((δ : ℝ) - 1) ^ 2) * hg +
      w506766 * ((1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2) +
      (1 + ε) * (w506766 * Real.log s + ld) + B) :
    ((δ : ℝ) - 3) * hx ≤ (3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * hg +
      (1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * ld + (max B 0 + r * (2 * (3 * (δ : ℝ)) ^ 7 + 2 * s)) := by
  have hX := w230112 δ hδ ε w316566 s hs
  have w597482 : 0 ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by positivity
  have w087246 := mul_le_mul_of_nonneg_left hX w121203
  have w105579 := mul_le_mul_of_nonneg_right w966196 w597482
  have w174466 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (1 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have w358612 : ε * ld ≤ 3 * ((δ : ℝ) - 1) ^ 2 * ε * ld := by
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hε0 w760782)
    linarith
  have w862949 : B ≤ max B 0 := le_max_left _ _
  ring_nf at h1 w087246 w105579 w358612 ⊢
  linarith

end w439130.w705092.w151119.w824449
