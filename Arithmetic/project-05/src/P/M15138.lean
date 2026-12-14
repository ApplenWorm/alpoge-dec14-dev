module
public import P.M51912
public import P.M94007

@[expose] public section

noncomputable section
namespace w387988.w430892.w097869
open NumberField MvPolynomial Module w439130.V.w618655 Height w870462.w485000

section Values
variable {K F γ : Type} [Field K] [Field F]

theorem v994837 (z : w439130.V.v294081 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w439130.V.v294081.val, hx]

theorem v939105 (z : w439130.V.v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [v994837 z (mul_mem ha hb), v994837 z ha, v994837 z hb, ← map_mul]
  rfl

theorem w921950 (z : w439130.V.v294081 K F) {c : γ → K} (hc : ∀ j, c j ∈ z.A) (P : MvPolynomial γ ℤ) :
    aeval c P ∈ z.A ∧ z.val (aeval c P) = aeval (fun j => z.val (c j)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    have hm : (m : K) ∈ z.A := intCast_mem _ m
    refine ⟨by simpa using hm, ?_⟩
    show z.val (aeval c (C m)) = aeval (fun j => z.val (c j)) (C m)
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast, v994837 z hm]
    have e : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [e, map_intCast]
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨w094685, w423175⟩ := hq
    refine ⟨by rw [map_add]; exact add_mem hp1 w094685, ?_⟩
    rw [map_add, map_add, v994837 z (add_mem hp1 w094685)]
    have e : (⟨aeval c p + aeval c q, add_mem hp1 w094685⟩ : z.A) = ⟨aeval c p, hp1⟩ + ⟨aeval c q, w094685⟩ := rfl
    rw [e, map_add, ← v994837 z hp1, ← v994837 z w094685, hp2, w423175]
  | mul_X p j hp =>
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨by rw [map_mul, aeval_X]; exact mul_mem hp1 (hc j), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, v939105 z hp1 (hc j), hp2]

end Values

section w262670
variable {F : Type} [Field F] [NumberField F]

theorem w387485 (x : F) (V : Finset (FinitePlace F)) :
    ∑ w ∈ V, Real.posLog (w x) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite :=
    (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => by
      simp only [Function.mem_support] at hw
      simp only [Function.mem_mulSupport]
      intro h1
      rw [h1, Real.posLog_one] at hw
      exact hw rfl
  rw [finsum_eq_sum_of_support_subset _ (s := V ∪ hfin.toFinset)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.posLog_nonneg

theorem w485512 (x : F) (V : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 x) + ∑ w ∈ V, Real.posLog (w.1 x) ≤ logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  have h2 := w387485 x V
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) + ∑ w ∈ V, Real.posLog (w x) ≤ _
  linarith

end w262670

theorem w635351 {G : ℕ → ℕ} (hG : w767388 G) (n m : ℕ) :
    ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G^[3] (n + m) := by
  set b := n + m
  have hb := hG.2 b
  have h1 : 2 ^ (n + 1) + 1 ≤ G b := by
    have := Nat.one_le_two_pow (n := n + 1)
    have h3 : 2 ^ (n + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ 2 (n + 1)] at h3
    omega
  have h2 : (n + 1) ^ m ≤ G b :=
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ b + 2) m).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hb
  have w075897 : b < G b := by
    have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    omega
  have hN : (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G (G b) :=
    calc (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G b ^ G b :=
          (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
      _ ≤ (G b + 2) ^ (G b + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G b) := hG.2 _
  have w875819 : G n ≤ G (G b) := hG.1 (by omega)
  have hY : 1 ≤ G (G b) := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 (G b))
  calc ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G (G b) ^ 2 * G (G b) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) w875819
    _ = G (G b) ^ 3 := by ring
    _ ≤ (G (G b) + 2) ^ (G (G b) + 2) :=
        (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G b)) := hG.2 _
    _ = G^[3] b := rfl

theorem w337729 {G : ℕ → ℕ} (hG : w767388 G) (hq : w332159 G) {K F γ : Type} [Field K] [Field F]
    [NumberField F] [Fintype γ] (n : ℕ) (c : γ → K) (z : w439130.V.v294081 K F) (hc : ∀ j, c j ∈ z.A)
    (hden : ∀ b : MvPolynomial γ ℤ, v992012 n b → aeval c b ≠ 0 → z.val (aeval c b) ≠ 0) :
    ∃ ν : AbsoluteValue F ℝ → ℝ, (∀ v, 1 ≤ ν v) ∧ (∀ v a, w913216 n c a → a ∈ z.A → v (z.val a) ≤ ν v) ∧
      ∀ V : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * Real.log (ν v.1) + ∑ w ∈ V, Real.log (ν w.1) ≤
        G^[3] (n + Fintype.card γ) * (finrank ℚ F + ∑ j, logHeight₁ (z.val (c j))) := by
  classical
  set w684624 : γ → F := fun j => z.val (c j) with hcz
  set w206550 := ((w977728 γ n) ×ˢ (w977728 γ n)).filter
    (fun p : MvPolynomial γ ℤ × MvPolynomial γ ℤ => v992012 n p.1 ∧ v992012 n p.2 ∧ aeval c p.2 ≠ 0) with w279519
  set q : MvPolynomial γ ℤ × MvPolynomial γ ℤ → F := fun p => aeval w684624 p.1 / aeval w684624 p.2 with w072005
  refine ⟨fun u => ∏ p ∈ w206550, max 1 (u (q p)), fun u => Finset.one_le_prod₀ fun p _ => le_max_left _ _, ?_, ?_⟩
  · rintro u a ⟨A, B, hA, hB, hB0, he⟩ ha
    have hp : (A, B) ∈ w206550 :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨w030427 hA, w030427 hB⟩, hA, hB, hB0⟩
    have hAv := w921950 z hc A
    have w500740 := w921950 z hc B
    have hmul : z.val (aeval c B) * z.val a = z.val (aeval c A) := by
      rw [← v939105 z w500740.1 ha, he]
    have hva : z.val a = q (A, B) := by
      show _ = aeval w684624 A / aeval w684624 B
      rw [← hAv.2, ← w500740.2, eq_div_iff (hden B hB hB0), mul_comm]
      exact hmul
    rw [hva]
    calc u (q (A, B)) ≤ max 1 (u (q (A, B))) := le_max_right _ _
      _ = ∏ p ∈ {(A, B)}, max 1 (u (q p)) := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ w206550, max 1 (u (q p)) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.2 hp)
            (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
  · intro V
    have w463900 : ∀ u : AbsoluteValue F ℝ,
        Real.log (∏ p ∈ w206550, max 1 (u (q p))) = ∑ p ∈ w206550, Real.posLog (u (q p)) := by
      intro u
      rw [Real.log_prod (fun p _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')]
      exact Finset.sum_congr rfl fun p _ => (Real.posLog_eq_log_max_one (u.nonneg _)).symm
    simp only [w463900]
    have hswap : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ p ∈ w206550, Real.posLog (v.1 (q p)) +
        ∑ w ∈ V, ∑ p ∈ w206550, Real.posLog (w.1 (q p)) =
        ∑ p ∈ w206550, (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 (q p)) +
          ∑ w ∈ V, Real.posLog (w.1 (q p))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have e1 : ∀ x : F, logHeight₁ x = finrank ℚ F * w351061.ht x := fun x => by
      show _ = _ * (logHeight₁ x / finrank ℚ F)
      field_simp
    set X : ℝ := finrank ℚ F + ∑ j, logHeight₁ (w684624 j) with hX
    have w966046 : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
    have w348626 : ∀ p ∈ w206550, logHeight₁ (q p) ≤ G n * X := by
      intro p hp
      obtain ⟨-, hb1, hb2, w055743⟩ := Finset.mem_filter.1 hp
      have w291978 := w921950 z hc p.2
      have w713276 : aeval w684624 p.2 ≠ 0 := by rw [← w291978.2]; exact hden p.2 hb2 w055743
      have w774704 := hq n F γ w684624 (q p) ⟨p.1, p.2, hb1, hb2, w713276, by simp only [w072005]; field_simp⟩
      calc logHeight₁ (q p) = finrank ℚ F * w351061.ht (q p) := e1 _
        _ ≤ finrank ℚ F * (G n * (1 + ∑ l, w351061.ht (w684624 l))) := mul_le_mul_of_nonneg_left w774704 hd.le
        _ = G n * (finrank ℚ F + ∑ l, finrank ℚ F * w351061.ht (w684624 l)) := by rw [← Finset.mul_sum]; ring
        _ = G n * X := by simp only [hX, e1]
    have w585466 : w206550.card ≤ ((2 ^ (n + 1) + 1) ^ (n + 1) ^ Fintype.card γ) ^ 2 :=
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul w591306 w591306)
    have w344235 : w206550.card * G n ≤ G^[3] (n + Fintype.card γ) :=
      (Nat.mul_le_mul_right _ w585466).trans (w635351 hG n _)
    calc _ ≤ ∑ p ∈ w206550, logHeight₁ (q p) := Finset.sum_le_sum fun p _ => w485512 (q p) V
      _ ≤ ∑ _p ∈ w206550, (G n * X : ℝ) := Finset.sum_le_sum w348626
      _ = ((w206550.card * G n : ℕ) : ℝ) * X := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ G^[3] (n + Fintype.card γ) * X := mul_le_mul_of_nonneg_right (by exact_mod_cast w344235) w966046

end w387988.w430892.w097869
