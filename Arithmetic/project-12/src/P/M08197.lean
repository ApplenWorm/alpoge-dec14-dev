import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w240650

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma w270189 (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma w857264 (r : ℝ) (k : ℤ) : w553964 (mk r k) = r := by
  simp [w553964, mk]

lemma w318744 (r : ℝ) (k : ℤ) : w875373 (mk r k) = -k := by
  simp [w875373, mk]


lemma w968866 {γ : Γ} (h : γ ≠ 0) : γ = mk (w553964 γ) (-w875373 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma v935861 (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma v044283 : mk 0 0 = 1 := rfl

lemma w291038 : w875373 (1 : Γ) = 0 := by rw [← v044283, w318744]; rfl

lemma w094607 : w553964 (1 : Γ) = 0 := by rw [← v044283, w857264]

lemma v568652 (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  rw [w968866 ha, w968866 hb, v935861, w318744, w318744, w318744]; ring

lemma w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  rw [w968866 ha, w968866 hb, v935861, w857264, w857264, w857264]

lemma w650837 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma w234412 {a : Γ} (ha : a ≠ 0) : w875373 a⁻¹ = -w875373 a := by
  have h := w295601 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [w291038] at h
  omega

lemma v884831 {a : Γ} (ha : a ≠ 0) (hl : w553964 a = 0) : a ≤ 1 ↔ 0 ≤ w875373 a := by
  have e := w968866 ha
  rw [hl] at e
  rw [e, ← v044283, v568652, w318744]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma v120212 {a : Γ} (ha : a ≠ 0) (hl : w553964 a = 0) : a < 1 ↔ 0 < w875373 a := by
  have e := w968866 ha
  rw [hl] at e
  rw [← not_le, e, ← v044283, v568652, w318744]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma w457133 {a : Γ} (ha : a ≠ 0) (hl : w553964 a < 0) : a < 1 := by
  have e := w968866 ha
  rw [← not_le, e, ← v044283, v568652]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma w805300 {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : w875373 a = 0) : w553964 a < 0 := by
  have e := w968866 ha
  rw [ho] at e
  rw [e, ← v044283, ← not_le, v568652] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma w129093 {a : Γ} (ha : a ≠ 0) (hl : w553964 a = 0) (ho : w875373 a = 0) : a = 1 := by
  rw [w968866 ha, hl, ho]; rfl

end w240650

namespace w240650
variable {K : Type} [Field K]

lemma w153852 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  w129093 (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (w573381.1 _) (w573381.2 c)

lemma w956983 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, w153852 w573381 hc, one_mul]

lemma w551342 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [w956983 w573381 hc]; exact pow_le_one' hX n

lemma w250023 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact w153852 w573381 hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (w551342 w573381 hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma v263823 [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra w713276
  push Not at w713276
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    w153852 w573381 (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact w713276 b ((mem_roots hp).1 hb)

lemma w955552 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [w956983 w573381 hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma w189563 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := w956983 w573381 (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (w955552 w573381 hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma w479613 {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : w875373 (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * w875373 (v RatFunc.X) := by
  rw [w189563 w573381 hX hp, w650837 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma w598958 (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma w267246 {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma w635994 (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end w240650

namespace w240650
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma w679183 (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (w573381 : w877358 K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ w875373 (v g) → 2 * -w875373 (v RatFunc.X) ≤ w875373 (v (D g))) ∧
      -w875373 (v RatFunc.X) ≤ w875373 (v (D g)) - w875373 (v g) := by
  have w966046 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : w875373 (v RatFunc.X) < 0 := by
    have := mt (v884831 w966046 (w573381.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have w158248 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have w105040 := w267246 D (a := algebraMap K[X] (RatFunc K) p) w158248
  rw [w598958 D hD, w598958 D hD, ← map_mul, ← map_mul, ← map_sub] at w105040
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at w105040
    exact hg ((mul_eq_zero.1 w105040).resolve_right (pow_ne_zero _ w158248))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have w506157 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have w008990 : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 w158248
  have e1 := congrArg (fun z => w875373 (v z)) w105040
  simp only [map_mul, map_pow] at e1
  rw [w295601 w506157 (pow_ne_zero _ w008990), w650837 w008990, w479613 w573381 hX hq, w479613 w573381 hX hr0] at e1
  have w173606 : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) w158248)
  have e2 : w875373 (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      w875373 (v (algebraMap K[X] (RatFunc K) q)) = w875373 (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← w295601 w173606 w008990, ← map_mul, div_mul_cancel₀ _ w158248]
  rw [w479613 w573381 hX hq, w479613 w573381 hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := w635994 p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := w875373 (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have w795580 : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left w795580 hp hlc)
        have h2 := w635994 p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma w727026 [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (w713276 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (w713276 i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have w246939 : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have w855329 : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (w713276 j)
  have e := w267246 D (a := algebraMap K[X] (RatFunc K) (u i0)) w855329
  rw [h0, zero_mul, w598958 D hD, w598958 D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (w713276 i0)).2 hb
  obtain ⟨s, hs, w361782⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (w713276 i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have w033666 : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 w033666 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have w718680 : s.eval b ≠ 0 := fun h' => w361782 (dvd_iff_isRoot.2 h')
    have w578897 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero w246939 (mul_ne_zero w578897 w718680) this

end w240650

namespace w240650

lemma w749994 {F : Type} [Field F] (N : ℕ) (L : List F) : (w111896 N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma v076777 {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : w469703.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', w681963⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ w681963
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, w827350, hsum⟩ := h1 x
    have w029106 : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (w827350 d)
    have := single_le_finsum d hfin w029106
    have := hnn d
    have := w827350 d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have w264725 : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (w264725 _ (C.conn x0)) d0) h4.ne'

end w240650

namespace w240650
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma w655293 (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (w825991 : w883844) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (w050337 : w439130.w559789.w897359 D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (w713276 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (w795580 : ∃ i, (u i).natDegree = d)
    (w237745 : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (w157548 : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (w573381 : w877358 K v)
    (w675665 : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → n ≤ w875373 (v (D g))) ∧ n - 1 ≤ w875373 (v (D g)) - w875373 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ w439130.w559789.w982453 D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ w875373 (w439130.w559789.w492462 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * w875373 (w (algebraMap K[X] (RatFunc K) m)) ∧
      (w875373 (v RatFunc.X) < 0 →
        0 < w875373 (w439130.w559789.w492462 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * w875373 (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have w421401 : ∀ g ∈ w439130.w559789.w982453 D δ U, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have w966046 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (w713276 i))
  have w230514 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : w875373 (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, v884831 w966046 (w573381.1 _)]; omega
    set k := -w875373 (v RatFunc.X) with hk
    have w532320 : 0 < k := by omega
    obtain ⟨i0, w802658⟩ := w795580
    have hnA : n746359 v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [w189563 w573381 hX1 (w713276 i)]
        apply pow_le_pow_right₀ hX1.le
        rcases w237745 i with h | h <;> omega
      · rw [← w802658, ← w189563 w573381 hX1 (w713276 i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have w472461 : ∀ i, v121985 v U i = 0 ∨ k * t ≤ v121985 v U i := by
      intro i
      have e : v121985 v U i = k * (d - (u i).natDegree) := by
        simp only [v121985]
        rw [hnA, w650837 w966046, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          w479613 w573381 hX1 (w713276 i), hk]
        ring
      rw [e]
      rcases w237745 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ w532320.le
        omega
    have hE := w825991 K (RatFunc K) D U w050337 w δ v (2 * k) k (k * t) w573381 w532320.le
      (mul_nonneg w532320.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := w679183 D hD w573381 hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ w472461 w421401
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : w875373 (v M) = -(k * m.natDegree) := by
      rw [hM, w479613 w573381 hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 w532320.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (v884831 w966046 (w573381.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ w875373 (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (v884831 (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (w573381.1 _)).1
        (w551342 w573381 hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := v263823 w573381 (w713276 i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, w250023 w573381 hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (w551342 w573381 hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : n746359 v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => w551342 w573381 hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := w875373 (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have w472461 : ∀ i, v121985 v U i = 0 ∨ max (7 - μ) 0 ≤ v121985 v U i := by
      intro i
      have e : v121985 v U i = w875373 (v (U i)) := by simp only [v121985, hnA, w291038, sub_zero]
      rw [e]
      have h0 := hpos (u i) (w713276 i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have w242314 : v (U i) < 1 := (v120212 (hvU i) (w573381.1 _)).2 h
        obtain ⟨b, w055743, hb⟩ := v263823 w573381 (w713276 i) w242314
        obtain ⟨s, hs⟩ := w157548 i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 w055743)
        have hs0 : s ≠ 0 := by rintro rfl; simp [w713276 i, hm] at hs
        have w755456 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [w755456]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (v120212 hb1 (w573381.1 _)).1 hb
        have e2 := congrArg (fun z => w875373 (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← w755456] at e2
        rw [w295601 (hvU i) w230514, w295601 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), w650837 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have w694113 : w875373 (v (U i)) + μ = 7 * w875373 (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          w875373 (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < w875373 (v (U i)) := h
        omega
    have hE := w825991 K (RatFunc K) D U w050337 w δ v n 1 (max (7 - μ) 0) w573381 zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using w675665 g hg) hδ w472461 w421401
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end w240650

theorem w240650 : w035431 := by
  intro w876472 w641307 hG
  obtain ⟨⟨⟨w561437, -, -, -⟩, -, w635249, -, -, -⟩, -, -, -, -, w510219, w736018, w825991, -, w512491⟩ :=
    hG
  intro u m d r hsum w713276 hoff hcop hd w795580 w237745 hm w157548
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := w876472 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have w050337 : w439130.w559789.w897359 D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (w713276 i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, w802658⟩ := w795580
      exact w240650.w727026 D hDX u w713276 hcop (i0 := i0) (w802658 ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := w439130.w559789.v929462 U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => w439130.w559789.w982453 D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun w842588 : Fin 4 × Fin 4 => U w842588.1 + U w842588.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have w286934 : ∀ δ, (T δ).Finite := fun δ =>
    (w240650.w749994 _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf w286934
  have h2 : ∀ x, (C.S x).w579066 2 < 1 := fun x => by simpa using (C.S x).small
  have w682118 : ∀ x w396367, (C.S x).w w396367 2 < 1 := by
    intro x w396367
    have h0 : (C.S x).w579066 2 ≠ 0 := ((C.S x).w579066).ne_zero_iff.2 two_ne_zero
    have w579870 : (C.S x).w w396367 2 ≠ 0 := ((C.S x).w w396367).ne_zero_iff.2 two_ne_zero
    exact w240650.w457133 w579870
      (by rw [(C.S x).size w396367 2]; exact w240650.w805300 h0 (h2 x) ((C.S x).w342915 2))
  have w254445 : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, w198150 (C.S x) t) ∧ w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧
        ∀ w396367, w702175 ((C.S x).w w396367) ((C.S x).δ w396367) (q w396367) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := w641307 (PadicAlgCl 2) D (C.S x) hDX (hdisc.w129731 x)
    obtain ⟨q0, w190203⟩ := w561437 (PadicAlgCl 2) _ D U w050337 _ _ t (h2 x) (C.S x).w121116 ht.1
    have hq : ∀ w396367, ∃ q, w702175 ((C.S x).w w396367) ((C.S x).δ w396367) q := fun w396367 => by
      obtain ⟨t', ht'⟩ := hdir w396367
      exact w561437 (PadicAlgCl 2) _ D U w050337 _ _ t' (w682118 x w396367) ((C.S x).ap w396367) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, w190203, hq⟩
  choose q0 q w878316 w190203 hq using w254445
  have hcont := fun x =>
    w635249 (PadicAlgCl 2) _ D U w050337 (C.S x) (q0 x) (q x) (w878316 x) (w190203 x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    w875373 (w439130.w559789.w492462 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * w875373 ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    w553964 (w439130.w559789.w492462 D (C.S x).w579066 (C.S x).δ0 U) + 14 * w553964 ((C.S x).w579066 M)
  have hL : ∀ x w396367, L x = w553964 (w439130.w559789.w492462 D ((C.S x).w w396367) ((C.S x).δ w396367) U) +
      14 * w553964 ((C.S x).w w396367 M) := by
    intro x w396367; simp only [L]; rw [hcont x w396367, (C.S x).size w396367 M]
  have w234761 : ∀ x w396367 (n : ℤ), 0 ≤ n → (C.S x).v728938 (T ((C.S x).δ w396367)) n w396367 →
      0 ≤ s ⟨x, w396367⟩ ∧ (n = 2 → 0 < s ⟨x, w396367⟩) := by
    rintro x w396367 n hn ⟨v, hlg, hc, w675665, hδ, w933533⟩
    have hb := w240650.w655293 D hDX w825991 u m d r w050337 w713276 hcop w795580 w237745 hm w157548 hlt
      ((C.S x).w w396367) ((C.S x).δ w396367) v n hn ⟨hlg, hc⟩ w675665 hδ w933533
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (w675665 RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, w240650.w291038, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ w396367, s ⟨x, w396367⟩ ≤ f w396367) ∧
      ∑ᶠ w396367, f w396367 ≤ 0 := by
    intro x
    obtain ⟨f, hf, w827350, hsum'⟩ :=
      w510219 (PadicAlgCl 2) _ D U w050337 (C.S x) (q0 x) (q x) (w878316 x) (w190203 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun w396367 => 14 * w875373 ((C.S x).w w396367 M)).Finite :=
      hfin.subset (fun w396367 w223204 => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at w223204; exact w223204.2)
    refine ⟨fun w396367 => f w396367 + 14 * w875373 ((C.S x).w w396367 M), ?_, fun w396367 => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro w396367 w223204
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at w223204
    · have := w827350 w396367
      simp only [v739766] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun w396367 => w875373 ((C.S x).w w396367 M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, w060250, w924505, w447933⟩ := (w512491 (PadicAlgCl 2) _ D U w050337 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl w060250)
    obtain ⟨-, w079641, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, w447933, w924505, l1, w079641]
    push_cast
    ring
  have h3 : ∀ x w396367, (¬ ∃ e', C.Edge ⟨x, w396367⟩ e') → 0 ≤ s ⟨x, w396367⟩ := by
    intro x w396367 hne'
    rcases C.kinds x w396367 with he | hfr | ⟨n, hn, w841737⟩
    · exact absurd he hne'
    · have h0 := (w736018 (PadicAlgCl 2) _ D U w050337 (C.S x) (q0 x) (q x) (w878316 x) (w190203 x) (hq x)
        w396367 B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, w043364⟩ := hfr
      have w126389 := hR M (Or.inr rfl)
      have a1 := (w043364 M w126389.1).2.2
      have a2 := (w043364 _ w126389.2).2.2
      have w646646 : (C.S x).w w396367 M ≠ 0 :=
        ((C.S x).w w396367).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, w240650.w234412 w646646] at a2
      simp only [v739766] at h0
      simp only [s]
      omega
    · exact (w234761 x w396367 n hn w841737).1
  exact w240650.v076777 C L s h1 h2' h3 (hdisc.up C.root)
    ((w234761 _ _ 2 (by norm_num) hdisc.top).2 rfl)

end w439130.w559789
