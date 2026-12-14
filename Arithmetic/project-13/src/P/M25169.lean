import P.M35784
import P.M59749

noncomputable section
namespace w439130.w906888.w487073
open NumberField Module w439130.v896959 w439130.w385435 w439130.w385435.v212767
open scoped nonZeroDivisors

namespace w139115

variable {F : Type} {ζ : Type} [Fintype ζ]

def w481695 (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem w042481 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem w435070 (f : F → ℝ) (z : ζ → F) : 1 ≤ w481695 f z := w042481 _ f z

theorem w381436 (f : F → ℝ) (z : ζ → F) : 0 < w481695 f z := one_pos.trans_le (w435070 f z)

theorem w284880 (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ w481695 f z := by
  classical
  rw [w481695, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (w042481 _ f z)

theorem w794667 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : w481695 f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem w663955 (f : F → ℝ) (z : ζ → F) : Real.log (w481695 f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem w107094 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def v495401 (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem w419595 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem w641127 (z : ζ → F) (v : FinitePlace F) :
    w355110 v ^ v495401 z v = w481695 v z := by
  rw [v495401, ← Finset.prod_pow_eq_pow_sum, w481695]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [w419595 (w646215.w403496 v), ← w646215.w046293 v hz]

theorem w443487 {z : ζ → F} {v : FinitePlace F} (h : w481695 v z = 1) :
    v495401 z v = 0 := by
  by_contra w713276
  have := one_lt_pow₀ (w646215.w403496 v) w713276
  rw [w641127, h] at this
  exact lt_irrefl _ this

theorem v483019 (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v w573381 => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at w573381
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v w573381 => ne_of_gt w573381
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v w573381 i => ?_⟩
  by_contra h
  exact w573381 ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem w414965 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [w646215.w105524 one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have w573381 := h (FinitePlace.mk v)
    rw [w646215.w046293 _ hx, FinitePlace.maximalIdeal_mk] at w573381
    by_contra hlt
    have := one_lt_zpow₀ (w646215.w403496 (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem w671160 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem w008938 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    w168457 x ≤ ν := by
  rw [w168457, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (w671160 (Real.exp_pos ν).le h))

theorem w098164 {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * w481695 v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * w481695 w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ w168457 n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        w168457 (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (w435070 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := w414965 hfin
  have w539228 : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (w284880 v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => w414965 (w539228 i)
  refine ⟨n, m, ?_, hn, w008938 hν fun w => ?_, fun i => ⟨by rw [hm, hn], w008938 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (w435070 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (w284880 w z i) (by positivity)).trans (hw w)

theorem w853522 (hB : w890842) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      w640820 F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * w640820 F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem w486936 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem w147759 (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (w481695 w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w481695 w z) := by
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← w098827, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem w406492 {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (w481695 w z))) (hc : c ≤ ν - Real.log M) : x * w481695 w z ≤
        Real.exp ν := by
  have he := w381436 w z
  calc x * w481695 w z ≤ M * Real.exp (c - Real.log (w481695 w z)) * w481695 w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem w904142 : 0 ≤ w836812 F := by
  rw [w836812]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem w907918 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem w566055 : 0 < w640820 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [w640820]
  positivity

theorem w582897 : Real.log (3 * w640820 F) ≤ 2 * w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := w904142 (F := F)
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * w640820 F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + w836812 F := by
    rw [w640820, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 w579870),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, w697787]
  nlinarith [w907918, mul_nonneg hl hr]

end w139115

open w139115 in
theorem w089453 : w139115 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := v483019 z
  have w647923 : ∀ v ∉ T, w481695 (⇑v) z = 1 := fun v w573381 => w794667 (hT v w573381)
  have hsupp : (Function.support fun v : FinitePlace F => (v495401 z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v w573381 => ?_
    by_contra h
    exact w573381 (by simp [w443487 (w647923 v h)])
  obtain ⟨I, w361376, w923890⟩ := w718867 F (fun v => (v495401 z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * w481695 v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ w355110 v ^ (-(v495401 z v : ℤ)) := (w361376 a).1 ha v
    rw [zpow_neg, zpow_natCast, w641127] at h
    calc v a * w481695 v z ≤ (w481695 v z)⁻¹ * w481695 v z :=
          mul_le_mul_of_nonneg_right h (w381436 _ _).le
      _ = 1 := inv_mul_cancel₀ (w381436 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have w671926 : 0 < A := by rw [hA, w923890]; exact Real.exp_pos _
  have w826553 : Real.log A = ∑ v ∈ T, Real.log (w481695 v z) := by
    rw [hA, w923890, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, w641127]
    · intro v w573381
      by_contra h
      exact w573381 (by simp [w443487 (w647923 v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w481695 w z) :=
      ⟨_, rfl⟩
  have w244452 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [w826553, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => w107094 (by positivity)
      · intro v w573381
        by_contra h
        exact w573381 (by
          show (v (z i)).posLog = 0
          rw [w107094 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [w107094 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, w663955, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < w640820 F := w566055
  have h3μ : 0 < 3 * w640820 F := by positivity
  have hcov := w582897 (F := F)
  have w239323 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * w640820 F)) := by
    rw [← w244452]
    have hsum : ∑ i, w351061.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [w351061.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * w640820 F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have w221587 : 0 ≤ ν := by
    have hfe : 0 ≤ w697787 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [w697787]
      linarith [w904142 (F := F)]
    have w774704 : 0 ≤ ∑ i, w351061.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have w536513 : c₀ ≤ ν - Real.log (3 * w640820 F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have w435530 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (w481695 w z)) = Real.log A := by
    rw [w147759, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, w782475, w407711⟩ := w853522 hB I (fun w => c₀ - Real.log (w481695 w z))
    (by rw [← hA, w435530, Real.exp_log w671926])
  have w828381 : u₀ ≠ 0 := w486936 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (w407711 w).1
  obtain ⟨n₀, m₀, w951737, hn₀, hl₀, hm₀⟩ := w098164 hmem w782475 w828381 w221587 fun w =>
    w406492 h3μ (w407711 w).2 w536513
  obtain ⟨u₁, w382844, hu₁⟩ := w853522 hB I
      (fun w => ν - Real.log (3 * w640820 F) - Real.log (w481695 w z))
    (by
      rw [← hA, w147759, ← hP, ← Real.exp_log w671926]
      exact Real.exp_le_exp.2 (by linarith))
  have w284879 : u₁ ≠ 0 := w486936 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, w087368, hn₁, hl₁, hm₁⟩ := w098164 hmem w382844 w284879 w221587 fun w =>
    w406492 h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨w951737, hl₀, hm₀⟩
    · exact ⟨w087368, hl₁, hm₁⟩
  · intro v w573381
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [w794667 w573381, Real.log_one, sub_zero] at h
    have hpos : 0 < w640820 F * Real.exp (ν - Real.log (3 * w640820 F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have w463900 := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at w463900
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        w907918
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr w828381
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport w828381).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v w573381; simp [w573381]
    have hTU : T ⊆ U := by rw [hU]; intro v w573381; simp [w573381]
    have w728137 : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one w828381
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v w573381 => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 w573381)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr w828381).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr w828381).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have w511414 : ∑ v ∈ U, Real.log (w481695 v z) = Real.log A := by
      rw [w826553]
      refine (Finset.sum_subset hTU fun v _ w573381 => ?_).symm
      rw [w647923 v w573381, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * w640820 F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * w640820 F) + c₀) - Real.log (w481695 w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (w407711 w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr w828381) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * w640820 F) + Real.log A := by
            rw [w147759, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * w481695 v z) := by
          refine Finset.sum_congr rfl fun v w573381 => ?_
          rw [w794667 (hS v w573381), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * w481695 v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (w381436 _ _)).le
              (hmem u₀ w782475 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (w481695 v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (w381436 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * w697787 F) := by
          rw [w728137, w511414, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end w439130.w906888.w487073
