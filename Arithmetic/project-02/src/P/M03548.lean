import P.M76444

noncomputable section

namespace w439130.w893729.v425721.w273670

open Filter Module Polynomial w848704

theorem w350812 {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → w687479}
    (h : w722995 U (B := fun _ => w687479) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.v865858 fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.w034967 _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.w034967 _ x).1 (hle hx)

theorem w932954 {F : Type} [Field F] [Algebra F w687479] {κ : Type} {b : κ → w687479} (hb : ∀ t, w231743 F (b t))
    {y : w687479} (hy : y ∈ Subfield.closure (Set.range b)) : w231743 F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F w687479).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem w445440 {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → w687479}
    (h : w722995 U (B := fun _ => w687479) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : w338622)
    (hpos : ∀ y : w687479, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, v010040.w066914 fun F _ _ _ => (∀ t, w231743 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have w295639 : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have w107972 : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have w264725 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => w350812 h a (p.coeff k).2
  have w462571 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [w264725, w462571, h.v201049 (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.v665726, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have w660186 : ∀ k ∈ Finset.range (p.natDegree + 1), w231743 F (φ i (p.coeff k : K)) :=
    fun k hk => w932954 hF (h1 k hk)
  choose! g hg using w660186
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have w911673 := hg p.natDegree (by simp)
    rw [h0, w295639.coeff_natDegree] at w911673
    simp only [up, map_zero, OneMemClass.coe_one, h5] at w911673
    exact zero_ne_one w911673
  have w190203 : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have w432456 : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F w687479 (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, w107972, h4]
  have w795580 : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, w646646, w463900, w573381⟩ := hD F (φ i c) q w190203 w432456
  refine ⟨M, w646646, w463900.trans ?_, w573381⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w795580) (Nat.cast_nonneg _)) (hpos _)

end w439130.w893729.v425721.w273670

namespace w439130.w893729.v425721

open Filter Module Polynomial w848704 w273670

theorem w778759 : w317058 := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, w052826, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : w687479, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, v010040.w066914 fun F _ _ _ => (∀ t, w231743 F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => w445440 h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [w369218 h hfeq, eventually_all.2 hn, hC, h.v915263 ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' w842969 hmul
  intro F _ _ _ hF
  choose M w646646 w463900 w573381 using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => w646646 s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (w646646 s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (w463900 s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have w083233 : ∀ m : ℕ, v (m : w687479) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : v359570 K := ⟨w687479, φ i, v⟩
    have hT := (hS K T T).1 τ
    have w230514 : 0 < v ((∏ s, M s : ℕ) : w687479) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => w646646 s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : w687479) ≤ v (M s : w687479) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => w083233 _)
    rcases eq_or_lt_of_le hT.1 with h0 | w337249
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one w337249]
    have w886785 : τ.v479243 S ≤ τ.v479243 T / v ((∏ s, M s : ℕ) : w687479) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg w337249.le w230514.le)
      rw [le_div_iff₀ w230514]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : w687479)
          = v ((∏ s, M s : ℕ) : w687479) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : w687479) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact w573381 s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.v479243 T := hT.2.2.1 t₀ w052826
    calc v ((∏ s, M s : ℕ) : w687479) * τ.v479243 S ≤ v ((∏ s, M s : ℕ) : w687479) * (τ.v479243 T / v ((∏ s, M s : ℕ) : w687479)) :=
          mul_le_mul_of_nonneg_left w886785 w230514.le
      _ = τ.v479243 T := mul_div_cancel₀ _ w230514.ne'

end w439130.w893729.v425721
