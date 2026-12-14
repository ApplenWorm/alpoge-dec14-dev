import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w759731

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w517037 (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

def v479103 : Subalgebra k k⸨X⸩ where
  carrier := {f | 0 ≤ f.order}
  mul_mem' {f g} hf hg := by
    by_cases h0 : f = 0
    · simp [h0]
    by_cases h1 : g = 0
    · simp [h1]
    simp only [Set.mem_ofPred_eq] at *
    rw [HahnSeries.order_mul h0 h1]; omega
  add_mem' {f g} hf hg := by
    by_cases h : f + g = 0
    · simp [h]
    exact le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h)
  algebraMap_mem' c := by
    show 0 ≤ (algebraMap k k⸨X⸩ c).order
    rw [w517037, HahnSeries.order_C]

theorem w219170 {f : k⸨X⸩} (hf : ∀ n : ℤ, n ≤ 0 → f.coeff n = 0) :
    f = 0 ∨ 1 ≤ f.order := by
  by_cases h : f = 0
  · exact Or.inl h
  refine Or.inr ?_
  by_contra h'
  have := HahnSeries.leadingCoeff_ne_zero.mpr h
  rw [HahnSeries.leadingCoeff_eq] at this
  exact this (hf _ (by omega))

theorem w007560 {f g : k⸨X⸩} (hf : f = 0 ∨ 1 ≤ f.order) (hg : 0 ≤ g.order) :
    (f * g).coeff 0 = 0 := by
  by_cases w029106 : f = 0
  · simp [w029106]
  by_cases hg0 : g = 0
  · simp [hg0]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul w029106 hg0]
  rcases hf with h | h
  · exact absurd h w029106
  · omega

theorem w986980 (c : k) : (algebraMap k k⸨X⸩ c).coeff 0 = c := by
  rw [w517037]
  simp [HahnSeries.C]

variable {x y : K} {j : K →ₐ[k] k⸨X⸩} {a b : k}

theorem w897038 (hj : w115927 j x y a b) {u : K} (hu : u ∈ Algebra.adjoin k {x, y}) :
    0 ≤ (j u).order := by
  have hle : Algebra.adjoin k {x, y} ≤ (v479103 (k := k)).comap j := by
    rw [Algebra.adjoin_le_iff]
    intro v w573381
    rcases w573381 with rfl | rfl
    · show j v ∈ v479103
      rw [hj.1]
      refine add_mem (Subalgebra.algebraMap_mem _ _) ?_
      show 0 ≤ (HahnSeries.single (1 : ℤ) (1 : k)).order
      rw [HahnSeries.order_single one_ne_zero]; norm_num
    · show 0 ≤ (j v).order
      rw [hj.2.1]
  exact hle hu

def v121055 (P : ValuationSubring K) (hP : ∀ c, algebraMap k K c ∈ P) : Subalgebra k K :=
  { P.toSubring with algebraMap_mem' := hP }

theorem w738497 (P : ValuationSubring K) (hP : ∀ c, algebraMap k K c ∈ P)
    (hx : P.valuation (x - algebraMap k K a) < 1) (hy : P.valuation (y - algebraMap k K b) < 1)
    {u : K} (hu : u ∈ Algebra.adjoin k {x, y}) : u ∈ P := by
  have hle : Algebra.adjoin k {x, y} ≤ v121055 P hP := by
    rw [Algebra.adjoin_le_iff]
    intro v w573381
    rcases w573381 with rfl | rfl
    · have h1 : v - algebraMap k K a ∈ P := (P.valuation_le_one_iff _).mp hx.le
      have : v = (v - algebraMap k K a) + algebraMap k K a := by ring
      show v ∈ P
      rw [this]; exact add_mem h1 (hP a)
    · have h1 : v - algebraMap k K b ∈ P := (P.valuation_le_one_iff _).mp hy.le
      have : v = (v - algebraMap k K b) + algebraMap k K b := by ring
      show v ∈ P
      rw [this]; exact add_mem h1 (hP b)
  exact hle hu

theorem w546601 {u : K} (hu : u ∈ Algebra.adjoin k {x, y}) :
    ∃ c : k, ∃ r ∈ Algebra.adjoin k {x, y}, ∃ s ∈ Algebra.adjoin k {x, y},
      u = algebraMap k K c + (x - algebraMap k K a) * r + (y - algebraMap k K b) * s := by
  induction hu using Algebra.adjoin_induction with
  | mem v w573381 =>
    rcases w573381 with rfl | rfl
    · exact ⟨a, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨b, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add u v _ _ w869067 w894043 =>
    obtain ⟨c, r, hr, s, hs, rfl⟩ := w869067
    obtain ⟨c', r', hr', s', hs', rfl⟩ := w894043
    exact ⟨c + c', r + r', add_mem hr hr', s + s', add_mem hs hs', by rw [map_add]; ring⟩
  | mul u v _ w573381 w869067 w894043 =>
    obtain ⟨c, r, hr, s, hs, rfl⟩ := w869067
    obtain ⟨c', r', hr', s', hs', h'⟩ := w894043
    refine ⟨c * c', algebraMap k K c * r' + r * v,
      add_mem (mul_mem (Subalgebra.algebraMap_mem _ c) hr') (mul_mem hr w573381),
      algebraMap k K c * s' + s * v,
      add_mem (mul_mem (Subalgebra.algebraMap_mem _ c) hs') (mul_mem hs w573381), ?_⟩
    rw [map_mul]
    linear_combination (algebraMap k K c) * h'

theorem w032533 (hj : w115927 j x y a b) (c : k) {r s : K} (hr : r ∈ Algebra.adjoin k {x, y})
    (hs : s ∈ Algebra.adjoin k {x, y}) :
    (j (algebraMap k K c + (x - algebraMap k K a) * r + (y - algebraMap k K b) * s)).coeff 0
      = c := by
  have hxa : j (x - algebraMap k K a) = HahnSeries.single (1 : ℤ) (1 : k) := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hyb : j (y - algebraMap k K b) = 0 ∨ 1 ≤ (j (y - algebraMap k K b)).order := by
    apply w219170
    intro n hn
    rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le hn with hn | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hj.2.1]; exact hn)]
      rw [w517037]
      simp [HahnSeries.C, hn.ne]
    · rw [hj.2.2.1, w986980, sub_self]
  have h1 : j (x - algebraMap k K a) = 0 ∨ 1 ≤ (j (x - algebraMap k K a)).order := by
    right; rw [hxa, HahnSeries.order_single one_ne_zero]
  rw [map_add, map_add, map_mul, map_mul, AlgHom.commutes, HahnSeries.coeff_add,
    HahnSeries.coeff_add, w986980, w007560 h1 (w897038 hj hr),
    w007560 hyb (w897038 hj hs)]
  ring

theorem w451159 (hj : w115927 j x y a b) : x - algebraMap k K a ≠ 0 := by
  intro h0
  have hxa : j (x - algebraMap k K a) = HahnSeries.single (1 : ℤ) (1 : k) := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  rw [h0, map_zero] at hxa
  exact HahnSeries.single_ne_zero one_ne_zero hxa.symm

variable (P : ValuationSubring K)

theorem v093008 (hj : w115927 j x y a b) (hP : ∀ c, algebraMap k K c ∈ P)
    (hx : P.valuation (x - algebraMap k K a) < 1) (hy : P.valuation (y - algebraMap k K b) < 1)
    {u : K} (hu : u ∈ Algebra.adjoin k {x, y}) (h0 : (j u).coeff 0 ≠ 0) : P.valuation u = 1 := by
  obtain ⟨c, r, hr, s, hs, rfl⟩ := w546601 (a := a) (b := b) hu
  rw [w032533 hj c hr hs] at h0
  have hm : P.valuation ((x - algebraMap k K a) * r + (y - algebraMap k K b) * s) < 1 := by
    apply Valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        ((P.valuation_le_one_iff r).mpr (w738497 P hP hx hy hr))) hx
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        ((P.valuation_le_one_iff s).mpr (w738497 P hP hx hy hs))) hy
  have hc0 : algebraMap k K c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap k K).injective]; exact h0
  have hc : 1 ≤ P.valuation (algebraMap k K c) := by
    have hi : P.valuation (algebraMap k K c⁻¹) ≤ 1 := (P.valuation_le_one_iff _).mpr (hP _)
    calc (1 : _) = P.valuation (algebraMap k K c * algebraMap k K c⁻¹) := by
          rw [map_inv₀, mul_inv_cancel₀ hc0, map_one]
      _ = P.valuation (algebraMap k K c) * P.valuation (algebraMap k K c⁻¹) := map_mul _ _ _
      _ ≤ P.valuation (algebraMap k K c) := mul_le_of_le_one_right' hi
  have hle : P.valuation (algebraMap k K c) ≤ 1 := (P.valuation_le_one_iff _).mpr (hP _)
  rw [add_assoc, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hm hc)]
  exact le_antisymm hle hc

theorem w997326 (hj : w115927 j x y a b) (G : k[X]) (hG : y ^ 2 = aeval x G) :
    ∃ h ∈ Algebra.adjoin k {x, y},
      (y - algebraMap k K b) * (y + algebraMap k K b) = (x - algebraMap k K a) * h := by
  obtain ⟨H, hH⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := a)
  have hy : y ∈ Algebra.adjoin k {x, y} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have w403411 : aeval x H ∈ Algebra.adjoin k {x, y} :=
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k x)
  have w000881 : aeval x G = algebraMap k K (G.eval a) + (x - algebraMap k K a) * aeval x H := by
    have := congrArg (aeval x) hH
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hb : G.eval a = b ^ 2 := by
    have e1 := w032533 hj (G.eval a - b ^ 2) w403411 (zero_mem _)
    have e2 := w032533 hj 0 (zero_mem _) (add_mem hy (Subalgebra.algebraMap_mem _ b))
    have : algebraMap k K (G.eval a - b ^ 2) + (x - algebraMap k K a) * aeval x H
        + (y - algebraMap k K b) * 0 = algebraMap k K 0 + (x - algebraMap k K a) * 0
        + (y - algebraMap k K b) * (y + algebraMap k K b) := by
      simp only [map_sub, map_pow, map_zero]; linear_combination -hG - w000881
    rw [this, e2] at e1
    exact sub_eq_zero.mp e1.symm
  have hb' : algebraMap k K (G.eval a) = algebraMap k K b ^ 2 := by rw [hb, map_pow]
  exact ⟨aeval x H, w403411, by linear_combination hG + w000881 + hb'⟩

theorem v855644 (hj : w115927 j x y a b) (G : k[X]) (hG : y ^ 2 = aeval x G) (h2 : (2 : k) ≠ 0)
    (hP : ∀ c, algebraMap k K c ∈ P)
    (hx : P.valuation (x - algebraMap k K a) < 1) (hy : P.valuation (y - algebraMap k K b) < 1) :
    ∀ n : ℕ, ∀ u ∈ Algebra.adjoin k {x, y}, u ≠ 0 → (j u).order = n →
      P.valuation u = P.valuation (x - algebraMap k K a) ^ n := by
  have hyA : y + algebraMap k K b ∈ Algebra.adjoin k {x, y} :=
    add_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) (Subalgebra.algebraMap_mem _ b)
  have w251616 : (j (y + algebraMap k K b)).coeff 0 ≠ 0 := by
    rw [map_add, AlgHom.commutes, HahnSeries.coeff_add, hj.2.2.1, w986980, ← two_mul]
    exact mul_ne_zero h2 hj.2.2.2
  have w390101 : j (y + algebraMap k K b) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero w251616
  have w773541 : (j (y + algebraMap k K b)).order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero w251616) (w897038 hj hyA)
  have w869903 : P.valuation (y + algebraMap k K b) = 1 := v093008 P hj hP hx hy hyA w251616
  have hxa : j (x - algebraMap k K a) = HahnSeries.single (1 : ℤ) (1 : k) := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have w275887 : y + algebraMap k K b ≠ 0 := fun h0 => w390101 (by rw [h0, map_zero])
  have hxK : x - algebraMap k K a ≠ 0 := w451159 hj
  obtain ⟨h, hh, hsq⟩ := w997326 hj G hG
  intro n
  induction n with
  | zero =>
    intro u hu hu0 ho
    have w844594 : j u ≠ 0 := (map_ne_zero j).mpr hu0
    have h1 : (j u).coeff 0 ≠ 0 := by
      have := HahnSeries.leadingCoeff_ne_zero.mpr w844594
      rwa [HahnSeries.leadingCoeff_eq, ho] at this
    rw [pow_zero]; exact v093008 P hj hP hx hy hu h1
  | succ n ih =>
    intro u hu hu0 ho
    obtain ⟨c, r, hr, s, hs, he⟩ := w546601 (a := a) (b := b) hu
    have hc : c = 0 := by
      rw [← w032533 hj c hr hs, ← he]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)
    subst hc
    have w537949 : r * (y + algebraMap k K b) + h * s ∈ Algebra.adjoin k {x, y} :=
      add_mem (mul_mem hr hyA) (mul_mem hh hs)
    have key : (y + algebraMap k K b) * u
        = (x - algebraMap k K a) * (r * (y + algebraMap k K b) + h * s) := by
      rw [he, map_zero]; linear_combination s * hsq
    have w343311 : r * (y + algebraMap k K b) + h * s ≠ 0 := by
      intro h0; apply mul_ne_zero w275887 hu0; rw [key, h0, mul_zero]
    have ho' : (j (r * (y + algebraMap k K b) + h * s)).order = n := by
      have := congrArg (fun w => (j w).order) key
      simp only [map_mul] at this
      rw [HahnSeries.order_mul w390101 ((map_ne_zero j).mpr hu0),
        HahnSeries.order_mul (by rw [hxa]; exact HahnSeries.single_ne_zero one_ne_zero)
          ((map_ne_zero j).mpr w343311), w773541, ho, hxa, HahnSeries.order_single one_ne_zero] at this
      push_cast at this; omega
    have := congrArg P.valuation key
    rw [map_mul, map_mul, w869903, one_mul, ih _ w537949 w343311 ho'] at this
    rw [this, pow_succ']

end w759731

theorem w759731 : w876191 := by
  intro _ k K _ _ _ G x y h2 _ _ hH j a b hj P hP hx hy z hz
  have w769612 : z ∈ IntermediateField.adjoin k {x, y} := by rw [hH.2.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp w769612
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (w759731.w897038 hj hr)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (w759731.w897038 hj hs)
  have vr := w759731.v855644 P hj G hH.2.1 h2 hP hx hy n r hr hr0 hn
  have w356495 := w759731.v855644 P hj G hH.2.1 h2 hP hx hy m s hs hs0 hm
  have w333658 : r / s ≠ 0 := div_ne_zero hr0 hs0
  have w472461 : (j (r / s)).order + m = n := by
    have e : r = r / s * s := (div_mul_cancel₀ r hs0).symm
    have := congrArg (fun w => (j w).order) e
    simp only [map_mul] at this
    rw [HahnSeries.order_mul ((map_ne_zero j).mpr w333658) ((map_ne_zero j).mpr hs0), hn, hm] at this
    omega
  by_contra hneg
  push Not at hneg
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = n + d + 1 := ⟨m - n - 1, by omega⟩
  have hπ : P.valuation (x - algebraMap k K a) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (w759731.w451159 hj)
  have w573381 : P.valuation (r / s) * P.valuation (x - algebraMap k K a) ^ (d + 1) = 1 := by
    have e : P.valuation (r / s) * P.valuation s = P.valuation r := by
      rw [← map_mul, div_mul_cancel₀ r hs0]
    rw [vr, w356495, hd] at e
    apply mul_left_cancel₀ (pow_ne_zero n hπ)
    rw [mul_one]
    refine Eq.trans ?_ e
    rw [add_assoc, pow_add _ n (d + 1)]
    ac_rfl
  have hle : P.valuation (r / s) ≤ 1 := (P.valuation_le_one_iff _).mpr hz
  have hlt : P.valuation (r / s) * P.valuation (x - algebraMap k K a) ^ (d + 1) < 1 := by
    calc _ ≤ P.valuation (x - algebraMap k K a) ^ (d + 1) := mul_le_of_le_one_left' hle
      _ = P.valuation (x - algebraMap k K a) ^ d * P.valuation (x - algebraMap k K a) :=
          pow_succ _ _
      _ ≤ P.valuation (x - algebraMap k K a) := mul_le_of_le_one_left' (pow_le_one' hx.le d)
      _ < 1 := hx
  exact absurd w573381 hlt.ne

end w439130.w705092.w113691
