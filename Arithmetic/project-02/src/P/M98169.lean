import P.M53770

noncomputable section

namespace w439130.w902588.w379812

open w439130.w902588
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w065257 {N : v752461 L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem w254488 {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem w887222 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem w120693 (N : v752461 L t) (b : w267866 L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : w635776 b.1 μ (Submodule.span Ω (Set.range e)))
    (w113067 : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.w492574 γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (w313712 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.w492574 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.v558892]
  | succ k ih =>
    intro hk
    obtain ⟨g, w469849, hg0, hgne, w815993⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have w706962 : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact w706962 _)
    have w612980 : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set w219224 : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single w219224 1
    have w237598 : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = w219224
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => w254488 e g p a
    obtain ⟨u, hu, hbu⟩ := w113067 U hUW _ (w706962 p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have w372449 : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (w706962 p) (hUW (w612980 a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz w219224
      simp [p, hg0 _ w219224 le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, w495259, w029894, w104049, w866823⟩ := happ (Finset.univ.image a0)
    have w101903 : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have w342386 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (w029894 a ha)
    have w463761 : ∀ m : ℕ, b.w492574 (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact w495259 a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (w463761 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, w065257 _ (w237598 j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, w065257 _ (w469849 i j)]
    have w143865 : (n : Ω) ≠ 0 := by
      intro h
      have h1 := w313712 n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set w814912 : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have w855655 : ∀ i, w814912 i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => w342386 m _ (w101903 i))
    have w738008 : ∀ i, γ (w814912 i) = w814912 i := by
      intro i
      simp only [w814912, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, w104049 _ (w101903 i)] at e1 e2
      linear_combination e2 - e1
    have w384193 : μ (∑ j, p j • e j - ∑ i, w814912 i • x i) ≤ d := by
      have w512847 : ∀ j, p j - ∑ i, w814912 i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ w143865, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [w814912, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, w814912 i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, w512847, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (w706962 p) (hUW (w612980 _))),
        map_inv₀, w313712 n hn.ne', inv_one, one_mul]
      refine (hU.v812981 _ _ fun m => W.sub_mem (w706962 p) (hUW (w612980 _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have w880922 : 0 < ε := div_pos w372449 (by positivity)
    choose a' w132225 w563195 using fun i => w866823 (w814912 i) (w855655 i) (w738008 i) ε w880922
    set w902116 : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have w982832 : ∀ j, w902116 j ∈ N.1 := fun j =>
      sub_mem (w237598 j) (sum_mem fun i _ => mul_mem (w132225 i) (w469849 i j))
    have w704004 : ∀ j : Fin r, k + 1 ≤ j.1 → w902116 j = 0 := by
      intro j hj
      have hjk : j ≠ w219224 := fun h => by rw [h] at hj; simp [w219224] at hj
      simp [w902116, p, hjk, fun i => hg0 i j (by omega)]
    set w106960 := ∑ j, w902116 j • e j
    have w309142 : w106960 = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have w414607 : w106960 ∈ W := w706962 w902116
    have w551604 : ∀ u ∈ U, d ≤ μ (w106960 + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (w612980 _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = w106960 + ∑ i, c i • x i := by
        rw [w309142]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have w566141 : μ w106960 ≤ d := by
      have h1 : w106960 = (∑ j, p j • e j - ∑ i, w814912 i • x i) + ∑ i, (w814912 i - a' i) • x i := by
        rw [w309142]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (w706962 p) (hUW (w612980 _))) _ (hUW (w612980 _))).trans (max_le w384193 ?_)
      rw [w815993]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (w814912 i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (w563195 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have w163990 : ∀ u ∈ U, μ w106960 ≤ μ (w106960 + u) := fun u hu => w566141.trans (w551604 u hu)
    have w915706 : w106960 ≠ 0 := by
      intro h0
      have h1 := w551604 0 U.zero_mem
      rw [h0, add_zero, hU.v558892] at h1
      exact (not_le.mpr w372449) h1
    refine ⟨Fin.snoc g w902116, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using w982832 j
      · simpa using w469849 i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using w704004 j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using w915706
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, w887222]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← w815993 fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • w106960) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ w106960)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • w106960 =
          c • (w106960 + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have w266882 : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (w612980 _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem w414607 (hUW (w612980 _))), hU.v647366 hUW w414607 w163990 (w612980 _),
        mul_max_of_nonneg _ _ (by positivity), w266882, max_comm]

end w439130.w902588.w379812
