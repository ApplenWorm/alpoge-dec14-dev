module
public import P.M41487
public import P.M35996

@[expose] public section

noncomputable section

namespace w387988.w206840

open MvPolynomial w351061 w439130.V.w618655

variable {F : Type} [Field F] [NumberField F]

private def w596139 (k B D : ℕ) (p : MvPolynomial (Fin 2) F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → Fin 2 →₀ ℕ) (c : ι → F), Fintype.card ι ≤ k ∧
    (∀ i, ht (c i) ≤ B) ∧ (∀ i, d i 0 + d i 1 ≤ D) ∧ p = ∑ i, monomial (d i) (c i)

private theorem w596139.mono {k B D k' B' D' : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : w596139 k B D p) (hk : k ≤ k') (hB : B ≤ B') (hD : D ≤ D') :
    w596139 k' B' D' p := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  exact ⟨ι, _, d, c, hι.trans hk, fun i => (hc i).trans (by exact_mod_cast hB),
    fun i => (hd i).trans hD, rfl⟩

private theorem w279925 {c : F} {B : ℕ} (hc : ht c ≤ B) : w596139 1 B 0 (C c) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => c, by simp, fun _ => hc, fun _ => by simp,
    by simp⟩

private theorem w747768 (B D : ℕ) : w596139 0 B D (0 : MvPolynomial (Fin 2) F) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim, fun i => i.elim,
    by simp⟩

private theorem w596139.add {k k' B D : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : w596139 k B D p) (hq : w596139 k' B D q) :
    w596139 (k + k') B D (p + q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, Sum.elim c a, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rintro (i | j)
    exacts [hc i, ha j]
  · rintro (i | j)
    exacts [hd i, he j]
  · rw [Fintype.sum_sum_type]
    rfl

private theorem w596139.mul {k B D k' B' D' : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : w596139 k B D p) (hq : w596139 k' B' D' q) :
    w596139 (k * k') (B + B') (D + D') (p * q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι × κ, inferInstance, fun x => d x.1 + e x.2, fun x => c x.1 * a x.2, ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hι hκ
  · push_cast
    exact (w748277 _ _).trans (add_le_add (hc x.1) (ha x.2))
  · simp only [Finsupp.add_apply]
    have := hd x.1
    have := he x.2
    omega
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul_monomial]

private theorem w160869 : w596139 1 0 0 (1 : MvPolynomial (Fin 2) F) := by
  simpa using w279925 (c := (1 : F)) (B := 0) (by simp)

private theorem w596139.pow {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : w596139 k B D p) (n : ℕ) : w596139 (k ^ n) (n * B) (n * D) (p ^ n) := by
  induction n with
  | zero => simpa using w160869
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp

private theorem w784443 {ι : Type} {k B D : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial (Fin 2) F} (hf : ∀ i ∈ s, w596139 k B D (f i)) :
    w596139 (s.card * k) B D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w747768 B D
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rwa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]

private theorem w718574 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (f a) (∑ i ∈ s, f i)]

private theorem w596139.w483221 {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : w596139 k B D p) :
    p.totalDegree ≤ D ∧ ∀ m, ht (p.coeff m) ≤ k * ((B : ℝ) + 1) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  refine ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_,
    fun m => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact hd i
  · have w463900 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    rw [coeff_sum]
    simp only [coeff_monomial]
    refine (w718574 _ _).trans ?_
    calc ∑ i, (ht (if d i = m then c i else 0) + Real.log 2) ≤ ∑ _i : ι, ((B : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ w463900
          split_ifs
          exacts [hc i, by simp]
      _ ≤ k * ((B : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr

omit [NumberField F] in
private theorem w005122 {P : MvPolynomial (Fin 2) F} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

omit [NumberField F] in
private theorem w797177 {P : MvPolynomial (Fin 2) F} {g : ℕ} (hP : P.totalDegree ≤ g) :
    P.support.card ≤ (g + 1) ^ 2 := by
  calc P.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) ?_ ?_
        · intro m hm
          have := w005122 (Finset.mem_coe.1 hm)
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
          omega
        · intro m _ m' _ h
          simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (g + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

private theorem w961882 {g : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : w602223 g P) : w596139 ((g + 1) ^ 2) g g P :=
  ⟨P.support, inferInstance, fun m => m.1, fun m => P.coeff m.1,
    by simpa using w797177 hP.1, fun _ => hP.2 _,
    fun m => (w005122 m.2).trans hP.1,
    by rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]; exact P.as_sum⟩

omit [NumberField F] in
private theorem w185019 (P : MvPolynomial (Fin 2) F) (Q : Fin 2 → MvPolynomial (Fin 2) F) :
    bind₁ Q P = ∑ m ∈ P.support, C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1) := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bind₁_monomial, Finset.prod_subset (Finset.subset_univ _), Fin.prod_univ_two]
  intro i _ hi
  rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

theorem w762933 : w224610 := by
  intro G G' hG g F _ _ P Q hP hQ
  have w220495 : ∀ m ∈ P.support, w596139 (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g)
      (g + (g * g + g * g)) (g * g + g * g) (C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1)) := by
    intro m hm
    have w795580 := (w005122 hm).trans hP.1
    have w462571 (i : Fin 2) (hi : m i ≤ g) :
        w596139 (((g + 1) ^ 2) ^ g) (g * g) (g * g) (Q i ^ m i) :=
      ((w961882 (hQ i)).pow (m i)).mono
        (Nat.pow_le_pow_right (by positivity) hi) (Nat.mul_le_mul_right _ hi)
        (Nat.mul_le_mul_right _ hi)
    exact ((w279925 (hP.2 m)).mul ((w462571 0 (by omega)).mul (w462571 1 (by omega)))).mono
      (one_mul _).le le_rfl (zero_add _).le
  have hsum := ((w784443 _ w220495).mono
    (Nat.mul_le_mul_right _ (w797177 hP.1)) le_rfl le_rfl).w483221
  rw [← w185019] at hsum
  have h := hG.1
  have c1 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have c2 : 2 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have hg : g ≤ G^[2] g := h.w016201 2 g
  have hK : (g + 1) ^ 2 ≤ G^[4] g := h.v049081 (h.v707039 hg c1) (h.up c2 (by norm_num))
  have w287891 : ((g + 1) ^ 2) ^ g ≤ G^[5] g := h.v049081 hK (h.up hg (by norm_num))
  have hA : (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) ≤ G^[7] g :=
    h.v904578 (h.up hK (by norm_num)) (h.v904578 w287891 w287891)
  have hgg : g * g + g * g ≤ G^[4] g := h.v707039 (h.v904578 hg hg) (h.v904578 hg hg)
  have hB : g + (g * g + g * g) + 1 ≤ G^[6] g :=
    h.v707039 (h.v707039 (h.up hg (by norm_num)) hgg) (h.up c1 (by norm_num))
  have hX := hG.le (h.v904578 hA (h.up hB (by norm_num))) (by norm_num : 8 ≤ 99)
  have w921895 : 0 < (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) := by positivity
  refine ⟨hsum.1.trans (le_trans ?_ hX), fun m => (hsum.2 m).trans ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ w921895)
  · exact_mod_cast hX

end w387988.w206840
