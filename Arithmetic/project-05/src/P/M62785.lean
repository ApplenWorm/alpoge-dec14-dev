module
public import P.M11679
public import P.M40274

@[expose] public section

namespace w000636

open NumberField Module w351061 w387988 Polynomial

def w448917 (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * w463161 d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + w463161 d n) +
    15 * w463161 d n + 5

theorem w148890 {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    w448917 A d n N ≤ w448917 A' d n N := by
  unfold w448917
  gcongr with k
  exact h k N

theorem w369185 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => w448917 A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have w462571 : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => w463161 p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold w463161
    exact add.comp (add.comp (w462571 3) (mul.comp (add.comp (add.comp (w462571 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (w462571 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (w462571 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (w462571 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold w448917
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem w285437 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem w878005 {A : ℕ → ℕ → ℕ} (hA : w043280 A) :
    w666079 (w448917 A) := by
  intro d n N ε hn hε F _ _ w418463 f w044520 hroots w639332 S μ w x z hμ hw hz hx w055033 hF
  obtain ⟨L, _, _, _, p, q, w810517, w112044, w774704, w395028, w167635⟩ :=
    w078460 d n F w418463 f w044520 hroots w639332
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have w131525 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (w463161 d n : ℝ) with w517777
  have w819175 : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have w317664 : 0 ≤ A' := Nat.cast_nonneg _
  have w010422 : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := w285437 L
  have w748681 : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * w647290 y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (w010422 _ w810517) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans w044520
  have w416264 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (w639332 i).map (IsScalarTower.toAlgHom ℤ F L)
  have w575759 : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (w167635 i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : w009707 n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [w106030, hF, map_mul]
  have key := w723072 w748681 hε'0 hg w416264 p q w395028 w575759 (w222682 L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.v790204 ((_root_.map_ne_zero _).2 hz) hx.v790204
    w055033.v790204 hF'
  rw [← map_div₀, w428660, w428660] at key
  have w862524 := w436699 (L := L) S
  have w687492 := w875128 (w222682 L S)
  have hμ0 := w552000 μ
  have w187296 : 0 ≤ w155489 f := Finset.sum_nonneg fun i _ => w552000 _
  have w121203 := w285437 F
  set X := 1 + w155489 f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (w774704 i).trans (mul_le_mul_of_nonneg_left (by linarith) w819175)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have w152520 : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (w552000 _) (w552000 _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) w317664
  have w694113 : (1 + ε') * (w698540 (w222682 L S) + ht μ) ≤ (1 + ε) * (w698540 S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have w033666 : ((w448917 A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [w448917, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      w517777]
    ring
  rw [w033666]
  nlinarith

end w000636
