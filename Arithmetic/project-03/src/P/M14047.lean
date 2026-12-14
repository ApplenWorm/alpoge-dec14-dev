module
public import P.M34543

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w334351 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : w (3 : F) ≤ 1 := by
  have h : w ((3 : ℤ) : F) ≤ 1 :=
    IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
      (fun u v => FinitePlace.add_le w u v)
  simpa using h

private lemma w662036 {F : Type} [Field F] [NumberField F] (S : Finset F)
    (hS : ∀ s ∈ S, s ≠ 0) : {w : FinitePlace F | ¬ ∀ s ∈ S, w s = 1}.Finite := by
  refine (S.finite_toSet.biUnion fun s hs => FinitePlace.hasFiniteMulSupport (hS s hs)).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hw
  obtain ⟨s, hs, h⟩ := hw
  exact Set.mem_biUnion hs h

private lemma w911193 {F : Type} [Field F] [NumberField F] {a b x : F} (w : FinitePlace F)
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hxw : w x ≤ 1) (i : Fin 3) : w (![x ^ 6, a ^ 3, b ^ 2] i) ≤ 1 := by
  fin_cases i
  · simpa [map_pow] using pow_le_one₀ (apply_nonneg w x) hxw (n := 6)
  · simpa [map_pow] using pow_le_one₀ (apply_nonneg w a) ha (n := 3)
  · simpa [map_pow] using pow_le_one₀ (apply_nonneg w b) hb (n := 2)

private lemma w396853 (hloc : w126154) {F : Type} [Field F] [NumberField F] {a b x y : F}
    (S : Finset F) (w459568 : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0)
    (w926297 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1) (w : FinitePlace F) :
    ∃ e, ((∀ s ∈ S, w s = 1) → w (w646645 a x y e) = 1 ∧ w (y * w662774 a x y e) = 1) ∧
      ∀ i, w 3 ^ 6 * w (![x ^ 6, a ^ 3, b ^ 2] i) ≤ w (y * w662774 a x y e) ^ 12 := by
  by_cases hg : ∀ s ∈ S, w s = 1
  · obtain ⟨w911673, ha, hb, hxw, hΔ⟩ := w926297 w hg
    obtain ⟨e, he, hu⟩ := w033542 hloc w w911673 ha hb hxw hΔ w459568 hx hy hdy
    refine ⟨e, fun _ => ⟨he, hu⟩, fun i => ?_⟩
    rw [hu, one_pow]
    have h := mul_le_mul (pow_le_one₀ (n := 6) (apply_nonneg w _) (w334351 w))
      (w911193 w ha hb hxw i) (apply_nonneg w _) zero_le_one
    rwa [one_mul] at h
  · obtain ⟨e, he⟩ := w324408 hloc w w459568 hx hy hdy
    exact ⟨e, fun h => absurd h hg, he⟩

theorem w974995 (hloc : w126154) {F : Type} [Field F] [NumberField F]
    {a b x y : F} (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) (w459568 : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0)
    (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0)
    (w926297 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1) :
    ∃ (p : InfinitePlace F → Fin 5) (q : FinitePlace F → Fin 5),
      (∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → w (w646645 a x y (q w)) = 1) ∧
      w557612 a b x - 1 ≤
        w556843 (fun v => w662774 a x y (p v)) (fun w => w662774 a x y (q w)) := by
  classical
  choose p hp using fun v : InfinitePlace F => w753535 hloc v w459568 hx hy hdy
  choose q hq using w396853 hloc S w459568 hx hy hdy w926297
  refine ⟨p, q, fun w hw => ((hq w).1 hw).1, ?_⟩
  rw [w557612, w556843]
  set V : Fin 3 → F := ![x ^ 6, a ^ 3, b ^ 2] with hV
  set L := w662774 a x y with hL
  have hV0 : V 0 ≠ 0 := by simpa [V] using hx
  have w536982 : V ≠ 0 := fun h => hV0 (by rw [h, Pi.zero_apply])
  have h3 : (3 : F) ≠ 0 := three_ne_zero
  have hT := w662036 S hS
  have w975856 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (V i) :=
    fun v => (InfinitePlace.pos_iff.2 hV0).trans_le
      (le_ciSup (f := fun i : Fin 3 => v (V i)) (Finite.bddAbove_range _) 0)
  have hinf : ∀ v : InfinitePlace F, 0 < v (y * L (p v)) ∧
      Real.log (⨆ i, v (V i)) ≤ 12 * Real.log (v (y * L (p v))) := by
    intro v
    have hM : ⨆ i, v (V i) ≤ v (y * L (p v)) ^ 12 := ciSup_le (hp v)
    have hf : 0 < v (y * L (p v)) := by
      refine lt_of_le_of_ne (apply_nonneg v _) fun h => ?_
      rw [← h, zero_pow (by norm_num)] at hM
      exact absurd ((w975856 v).trans_le hM) (lt_irrefl 0)
    refine ⟨hf, ?_⟩
    have h := Real.log_le_log (w975856 v) hM
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have w165435 : ∀ v : InfinitePlace F,
      Real.log (v (L (p v))) = Real.log (v (y * L (p v))) - Real.log (v y) := by
    intro v
    have hf := (hinf v).1
    rw [map_mul] at hf ⊢
    have w262360 : v (L (p v)) ≠ 0 := fun h => by rw [h, mul_zero] at hf; exact lt_irrefl 0 hf
    rw [Real.log_mul (InfinitePlace.pos_iff.2 hy).ne' w262360]
    ring
  have w869803 : ∀ w : FinitePlace F, 0 < ⨆ i, w (V i) :=
    fun w => (FinitePlace.pos_iff.2 hV0).trans_le
      (le_ciSup (f := fun i : Fin 3 => w (V i)) (Finite.bddAbove_range _) 0)
  have hfin : ∀ w : FinitePlace F, 0 < w (y * L (q w)) ∧
      6 * Real.log (w 3) + Real.log (⨆ i, w (V i)) ≤ 12 * Real.log (w (y * L (q w))) := by
    intro w
    have w330745 : 0 < w 3 ^ 6 := pow_pos (FinitePlace.pos_iff.2 h3) 6
    have hM : ⨆ i, w (V i) ≤ w (y * L (q w)) ^ 12 / w 3 ^ 6 :=
      ciSup_le fun i => (le_div_iff₀' w330745).2 ((hq w).2 i)
    have hf : 0 < w (y * L (q w)) := by
      refine lt_of_le_of_ne (apply_nonneg w _) fun h => ?_
      rw [← h, zero_pow (by norm_num), zero_div] at hM
      exact absurd ((w869803 w).trans_le hM) (lt_irrefl 0)
    refine ⟨hf, ?_⟩
    have h := Real.log_le_log (w869803 w) hM
    rw [Real.log_div (pow_pos hf 12).ne' w330745.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have w595197 : ∀ w : FinitePlace F,
      Real.log (w (L (q w))) = Real.log (w (y * L (q w))) - Real.log (w y) := by
    intro w
    have hf := (hfin w).1
    rw [map_mul] at hf ⊢
    have w262360 : w (L (q w)) ≠ 0 := fun h => by rw [h, mul_zero] at hf; exact lt_irrefl 0 hf
    rw [Real.log_mul (FinitePlace.pos_iff.2 hy).ne' w262360]
    ring
  have w629145 : (Function.support fun w : FinitePlace F => Real.log (w (y * L (q w)))).Finite := by
    refine hT.subset fun w hw => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hw ⊢
    exact fun hg => hw (by rw [((hq w).1 hg).2, Real.log_one])
  have w568814 : (Function.support fun w : FinitePlace F => Real.log (w y)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    exact fun h => hw (by rw [h, Real.log_one])
  have w197372 : (Function.support fun w : FinitePlace F => 6 * Real.log (w 3)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport h3).subset fun w hw => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    exact fun h => hw (by rw [h, Real.log_one, mul_zero])
  have w069919 : (Function.support fun w : FinitePlace F => Real.log (⨆ i, w (V i))).Finite := by
    refine (hT.union (FinitePlace.hasFiniteMulSupport hx)).subset fun w hw => ?_
    simp only [Function.mem_support] at hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_mulSupport] at hc
    obtain ⟨hg, hx1⟩ := hc
    obtain ⟨-, ha, hb, hxw, -⟩ := w926297 w hg
    have hle : ⨆ i, w (V i) ≤ 1 := ciSup_le fun i => w911193 w ha hb hxw i
    have w112245 : 1 ≤ ⨆ i, w (V i) :=
      le_ciSup_of_le (f := fun i : Fin 3 => w (V i)) (Finite.bddAbove_range _) 0 (by simp [V, map_pow, hx1])
    exact hw (by rw [le_antisymm hle w112245, Real.log_one])
  have w206104 : (Function.support fun w : FinitePlace F => 12 * Real.log (w (y * L (q w)))).Finite := by
    refine w629145.subset fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    exact right_ne_zero_of_mul hw
  have w819848 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v y) + ∑ᶠ w : FinitePlace F, Real.log (w y) = 0 := by
    have h := NumberField.prod_abs_eq_one hy
    have h' := congrArg Real.log h
    rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
      Real.log_prod (fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy).ne'),
      Real.log_finprod (fun w => FinitePlace.pos_iff.2 hy), Real.log_one] at h'
    simpa only [Real.log_pow] using h'
  have w580115 : ∑ᶠ w : FinitePlace F, Real.log (w 3) = -((finrank ℚ F : ℝ) * Real.log 3) := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 h3), FinitePlace.prod_eq_inv_abs_norm h3,
      ← map_ofNat (algebraMap ℚ F) 3, Algebra.norm_algebraMap]
    push_cast
    rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  have hH : logHeight V = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (V i)) +
      ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w (V i)) := by
    have hpos : 0 < ∏ᶠ w : FinitePlace F, ⨆ i, w (V i) :=
      finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos) w869803
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq w536982,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (w975856 v).ne') hpos.ne',
      Real.log_prod (fun v _ => pow_ne_zero _ (w975856 v).ne'), Real.log_finprod w869803]
    simp only [Real.log_pow]
  have w926984 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (L (p v))) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y * L (p v))) -
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v y) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [w165435 v]; ring
  have w674138 : ∑ᶠ w : FinitePlace F, Real.log (w (L (q w))) =
      ∑ᶠ w : FinitePlace F, Real.log (w (y * L (q w))) - ∑ᶠ w : FinitePlace F, Real.log (w y) := by
    rw [← finsum_sub_distrib w629145 w568814]
    exact finsum_congr w595197
  have w477802 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (V i)) ≤
      12 * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y * L (p v))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc (v.mult : ℝ) * Real.log (⨆ i, v (V i)) ≤ (v.mult : ℝ) * (12 * Real.log (v (y * L (p v)))) :=
          mul_le_mul_of_nonneg_left (hinf v).2 (Nat.cast_nonneg _)
      _ = 12 * ((v.mult : ℝ) * Real.log (v (y * L (p v)))) := by ring
  have w864324 : 6 * ∑ᶠ w : FinitePlace F, Real.log (w 3) + ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w (V i)) ≤
      12 * ∑ᶠ w : FinitePlace F, Real.log (w (y * L (q w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib w197372 w069919]
    exact finsum_le_finsum ((w197372.union w069919).subset (Function.support_add _ _)) w206104
      fun w => (hfin w).2
  have w317100 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hn : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : ∀ X : ℝ, (X / finrank ℚ F + 1) * (12 * finrank ℚ F) = 12 * X + 12 * finrank ℚ F := fun X => by
    field_simp
  rw [w926984, w674138, hH, sub_le_iff_le_add, div_le_iff₀ (by positivity), hX]
  nlinarith [mul_le_mul_of_nonneg_left w317100 hn.le]

end w387988.Integral
