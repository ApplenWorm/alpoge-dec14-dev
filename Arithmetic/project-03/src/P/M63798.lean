module
public import P.M26121
public import P.M52950
public import P.M12819

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Polynomial

section w863251

variable {K : Type} [Field K] [NumberField K]

private theorem w647964 : w321066 (0 : K) = 0 := by
  rw [w070094.1 K, Height.logHeight₁_zero, zero_div]

private theorem w123635 : w321066 (1 : K) = 0 := by
  rw [w070094.1 K, Height.logHeight₁_one, zero_div]

private theorem w809723 (x : K) : w321066 (-x) = w321066 x := by
  rw [w070094.1 K, w070094.1 K, Height.logHeight₁_neg]

private theorem w649448 (m : Multiset K) {η : ℝ}
    (h : ∀ x ∈ m, w321066 x ≤ η) :
    w321066 m.sum ≤ Multiset.card m * (η + Real.log 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [w647964]
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have w081924 := (w930033 w070094 K a m.sum).2
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

private def w183101 (t : ℕ × ℕ × K) : K[X][X] := monomial t.1 (monomial t.2.1 t.2.2)

private def w964605 (c : ℕ) (η : ℝ) (D : ℕ) (P : K[X][X]) : Prop :=
  ∃ m : Multiset (ℕ × ℕ × K), Multiset.card m ≤ c ∧
    (∀ t ∈ m, w321066 t.2.2 ≤ η ∧ t.2.1 ≤ D) ∧ P = (m.map w183101).sum

private theorem w964605.v558824 {c c' D D' : ℕ} {η η' : ℝ} {P : K[X][X]}
    (h : w964605 c η D P) (hc : c ≤ c') (hη : η ≤ η') (hD : D ≤ D') :
    w964605 c' η' D' P := by
  obtain ⟨m, hm, hh, rfl⟩ := h
  exact ⟨m, hm.trans hc, fun t ht => ⟨(hh t ht).1.trans hη, (hh t ht).2.trans hD⟩, rfl⟩

private theorem w554239 {η : ℝ} (hη : 0 ≤ η) (D : ℕ) :
    w964605 1 η D (1 : K[X][X]) := by
  refine ⟨{(0, 0, 1)}, by simp, ?_, ?_⟩
  · intro t ht
    rw [Multiset.mem_singleton] at ht
    subst ht
    exact ⟨by rw [w123635]; exact hη, Nat.zero_le D⟩
  · simp [w183101]

private theorem w964605.add {c₁ c₂ D : ℕ} {η : ℝ} {P Q : K[X][X]}
    (hP : w964605 c₁ η D P) (hQ : w964605 c₂ η D Q) :
    w964605 (c₁ + c₂) η D (P + Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨m₁ + m₂, by rw [Multiset.card_add]; omega, ?_, by rw [Multiset.map_add, Multiset.sum_add]⟩
  intro t ht
  rcases Multiset.mem_add.1 ht with ht | ht
  · exact hh₁ t ht
  · exact hh₂ t ht

private theorem w964605.v480196 {c D : ℕ} {η : ℝ} {P : K[X][X]}
    (hP : w964605 c η D P) : w964605 c η D (-P) := by
  obtain ⟨m, hc, hh, rfl⟩ := hP
  refine ⟨m.map fun t => (t.1, t.2.1, -t.2.2), by simpa using hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact ⟨by rw [w809723]; exact (hh s hs).1, (hh s hs).2⟩
  · rw [Multiset.map_map, ← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [w183101]

omit [NumberField K] in
private theorem w827670 (m₁ m₂ : Multiset (ℕ × ℕ × K)) :
    (m₁.map w183101).sum * (m₂.map w183101).sum =
      ((m₁ ×ˢ m₂).map fun p => w183101
        (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)).sum := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, add_mul, ih, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun s _ => ?_
    simp [w183101, monomial_mul_monomial]

private theorem w964605.mul {c₁ c₂ D₁ D₂ : ℕ} {η₁ η₂ : ℝ} {P Q : K[X][X]}
    (hP : w964605 c₁ η₁ D₁ P) (hQ : w964605 c₂ η₂ D₂ Q) :
    w964605 (c₁ * c₂) (η₁ + η₂) (D₁ + D₂) (P * Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨(m₁ ×ˢ m₂).map fun p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2), ?_, ?_,
    by rw [w827670, Multiset.map_map]; rfl⟩
  · rw [Multiset.card_map, Multiset.card_product]
    exact Nat.mul_le_mul hc₁ hc₂
  · intro t ht
    obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := Multiset.mem_map.1 ht
    rw [Multiset.mem_product] at hp
    exact ⟨((w930033 w070094 K _ _).1).trans
      (add_le_add (hh₁ t₁ hp.1).1 (hh₂ t₂ hp.2).1), add_le_add (hh₁ t₁ hp.1).2 (hh₂ t₂ hp.2).2⟩

private theorem w964605.v566596 {c D : ℕ} {η : ℝ} {P : K[X][X]} (s : ℤˣ)
    (hP : w964605 c η D P) : w964605 c η D (s • P) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hP
  · simpa using hP.v480196

private theorem w404040 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, w964605 c η D (f i)) :
    w964605 (s.card * c) η D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).v558824 ?_ le_rfl le_rfl
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

private theorem w266418 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, w964605 c η D (f i)) :
    w964605 (c ^ s.card) (s.card * η) (s.card * D) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w554239 (K := K) le_rfl 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (w964605.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).v558824 ?_ ?_ ?_ <;>
      rw [Finset.card_insert_of_notMem ha]
    · rw [pow_succ, mul_comm]
    · push_cast
      linarith
    · nlinarith

omit [NumberField K] in
private theorem w491165 (m : Multiset (ℕ × ℕ × K)) (i l : ℕ) :
    (((m.map w183101).sum).coeff i).coeff l =
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, ih, w183101]
    congr 1
    by_cases h₁ : t.1 = i <;> by_cases h₂ : t.2.1 = l <;> simp [h₁, h₂, coeff_monomial]

omit [NumberField K] in
private theorem w380064 (m : Multiset (ℕ × ℕ × K)) {D : ℕ}
    (h : ∀ t ∈ m, t.2.1 ≤ D) (i : ℕ) : (((m.map w183101).sum).coeff i).natDegree ≤ D := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add]
    refine natDegree_add_le_of_degree_le ?_ (ih fun s hs => h s (Multiset.mem_cons_of_mem hs))
    rw [w183101, coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (h t (Multiset.mem_cons_self t m))
    · simp

private theorem w353856 {ι : Type} [DecidableEq ι] (T : ℕ) (hA : ℝ)
    (hA₀ : 0 ≤ hA) (A : Matrix ι ι K[X]) (w795580 : ∀ a b, (A a b).natDegree ≤ T)
    (w774704 : ∀ a b l, w321066 ((A a b).coeff l) ≤ hA) (a b : ι) :
    w964605 (T + 2) hA 1
      ((if a = b then C X else 0) - (A a b).map C) := by
  refine ⟨(Multiset.range (T + 1)).map (fun l => (l, 0, -(A a b).coeff l)) +
    {(0, 1, if a = b then 1 else 0)}, by simp, ?_, ?_⟩
  · intro t ht
    rcases Multiset.mem_add.1 ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨by rw [w809723]; exact w774704 a b l, Nat.zero_le 1⟩
    · rw [Multiset.mem_singleton] at ht
      subst ht
      refine ⟨?_, le_rfl⟩
      split_ifs
      · rw [w123635]; exact hA₀
      · rw [w647964]; exact hA₀
  · have w428092 : (A a b).map C =
        ∑ l ∈ Finset.range (T + 1), monomial l (monomial 0 ((A a b).coeff l)) := by
      conv_lhs => rw [as_sum_range' ((A a b).map C) (T + 1)
        (Nat.lt_succ_of_le ((natDegree_map_le).trans (w795580 a b)))]
      simp [coeff_map, monomial_zero_left]
    have hdiag : (if a = b then C X else 0 : K[X][X]) =
        monomial 0 (monomial 1 (if a = b then 1 else 0)) := by
      split_ifs <;> simp [monomial_zero_left, monomial_one_one_eq_X]
    rw [w428092, hdiag, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_singleton,
      Multiset.sum_singleton, sub_eq_add_neg, add_comm, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_neg, Finset.range_val]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun l _ => ?_
      simp [w183101]

end w863251

theorem w873542 : w136042 := by
  intro K _ _ ι _ _ T hA A w795580 w774704
  have hrep : w964605 ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι)
      (Fintype.card ι * (hA : ℝ)) (Fintype.card ι) (w681034 A) := by
    rw [w681034, Matrix.det_apply]
    have hsum := w404040 Finset.univ _ fun σ _ =>
      (w266418 (s := Finset.univ) (η := (hA : ℝ)) _
        fun i _ => w353856 T hA (Nat.cast_nonneg hA) A w795580 w774704 (σ i) i
        ).v566596 (Equiv.Perm.sign σ)
    simpa [Finset.card_univ, Fintype.card_perm, Matrix.of_apply] using hsum
  obtain ⟨m, hc, hh, hP⟩ := hrep
  refine ⟨fun i l => ?_, fun i => ?_⟩
  · rw [hP, w491165]
    have hη : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) := by positivity
    have hle := w649448
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0) (η := Fintype.card ι * (hA : ℝ))
      fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      split_ifs
      · exact (hh t ht).1
      · rw [w647964]; exact hη
    rw [Multiset.card_map] at hle
    have hc' : (Multiset.card m : ℝ) ≤
        ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι : ℕ) := by exact_mod_cast hc
    have w463900 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine hle.trans ?_
    rw [w439661]
    push_cast at hc' ⊢
    have hpos : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    calc (Multiset.card m : ℝ) * (Fintype.card ι * (hA : ℝ) + Real.log 2)
        ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + Real.log 2) := mul_le_mul_of_nonneg_right hc' hpos
      _ ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + 1) := by gcongr
  · rw [hP]
    exact w380064 m (fun t ht => (hh t ht).2) i

end w439130.v447140.v804606
