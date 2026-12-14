import Mathlib
import P.M49818
import P.M05466
import P.M72770
import P.M95921

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w026855

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

def w153357 (P : Polynomial w028937) : ℕ := ∑ i ∈ P.support, w061632 (P.coeff i)

theorem w098108 : w061632 (0 : w028937) = 0 := by simp [w061632]

theorem w802902 (P : Polynomial w028937) (S : Finset ℕ) (h : P.support ⊆ S) :
    w153357 P = ∑ i ∈ S, w061632 (P.coeff i) := by
  unfold w153357
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, w098108]

theorem w932969 (a b : w028937) : w061632 (a + b) ≤ w061632 a + w061632 b := by
  have := (w527606 (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem w311333 (a b : w028937) : w061632 (a * b) ≤ w061632 a * w061632 b := (w751437 _ a b).1

theorem w378375 (P Q : Polynomial w028937) : w153357 (P + Q) ≤ w153357 P + w153357 Q := by
  classical
  rw [w802902 (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    w802902 P (P.support ∪ Q.support) Finset.subset_union_left,
    w802902 Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact w932969 _ _

theorem w926822 {ι : Type*} (s : Finset ι) (f : ι → Polynomial w028937) :
    w153357 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w153357 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w153357]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w378375 _ _).trans (Nat.add_le_add_left ih _)

theorem w821143 (n : ℕ) (a : w028937) : w153357 (Polynomial.monomial n a) ≤ w061632 a := by
  classical
  rw [w802902 _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem w690951 (P Q : Polynomial w028937) : w153357 (P * Q) ≤ w153357 P * w153357 Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, w153357 (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        w926822 _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, w061632 (P.coeff i) * w061632 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (w926822 _ _).trans (Finset.sum_le_sum fun j _ =>
            (w821143 _ _).trans (w311333 _ _))
    _ = w153357 P * w153357 Q := by rw [w153357, w153357, Finset.sum_mul_sum]

theorem w687064 : w061632 (1 : w028937) = 1 := by simp [w061632]

theorem w185874 (a : w028937) : w153357 (Polynomial.C a) ≤ w061632 a := by
  rw [← Polynomial.monomial_zero_left]; exact w821143 _ _

theorem w873395 : w153357 (Polynomial.X : Polynomial w028937) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (w821143 _ _).trans w687064.le

theorem w815376 (P : Polynomial w028937) (i : ℕ) : w153357 (P ^ i) ≤ w153357 P ^ i := by
  induction i with
  | zero => simpa using (w185874 1).trans w687064.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (w690951 _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem w385413 (f : w028937 →+* w028937) (P : Polynomial w028937) (d Mf : ℕ)
    (hf : ∀ a : w028937, a.totalDegree ≤ d → w061632 (f a) ≤ w061632 a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : w153357 (P.map f) ≤ w153357 P * Mf := by
  rw [w802902 _ P.support (Polynomial.support_map_subset f P), w153357, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def w689164 (P : Polynomial w028937) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem w077221 {P : Polynomial w028937} {a b a' b' : ℕ} (h : w689164 P a b) (ha : a ≤ a') (hb : b ≤ b') :
    w689164 P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem w863222 {P Q : Polynomial w028937} {a b : ℕ} (hP : w689164 P a b) (hQ : w689164 Q a b) : w689164 (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem w821859 (a b : ℕ) : w689164 0 a b := fun n => by simp

theorem w157098 {ι : Type*} (s : Finset ι) (f : ι → Polynomial w028937) {a b : ℕ}
    (h : ∀ i ∈ s, w689164 (f i) a b) : w689164 (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w821859 a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact w863222 (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w528744 {P Q : Polynomial w028937} {a a' b : ℕ} (hP : w689164 P a b) (hQ : w689164 Q a' b) :
    w689164 (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem w570680 (p : w028937) (a b : ℕ) (h : p.totalDegree ≤ a) : w689164 (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem w048082 (p : w028937) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    w689164 (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem w915149 (b : ℕ) : w689164 (Polynomial.X : Polynomial w028937) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem w084042 (a b : ℕ) : w689164 (1 : Polynomial w028937) a b := by
  simpa using w570680 1 a b (by simp)

theorem w105289 {P : Polynomial w028937} {a b : ℕ} (h : w689164 P a b) (i : ℕ) : w689164 (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using w084042 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact w528744 ih h

theorem w611595 {P : Polynomial w028937} {a b : ℕ} (h : w689164 P a b) (h0 : P.coeff 0 = 0) :
    w689164 P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem w422852 (f : w028937 →+* w028937) {P : Polynomial w028937} {a b : ℕ}
    (hf : ∀ p : w028937, (f p).totalDegree ≤ p.totalDegree) (h : w689164 P a b) : w689164 (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem w329629 (a : ℤ) : w061632 (C a : w028937) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, w061632]
  · rw [MvPolynomial.C_apply, w061632, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem w117332 (i : Fin 10) : w061632 (X i : w028937) = 1 := by
  classical
  simp [w061632, MvPolynomial.support_X]

theorem w746818 (b : Y) : (w392162 b).totalDegree ≤ b.totalDegree ∧ w061632 (w392162 b) ≤ w061632 b := by
  have h := w836432 (Fin 5) (Fin 10) b w171756
  refine ⟨h.2 fun i => by simp [w171756], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [w171756, w117332]
  simpa [w392162] using this

theorem w638167 (j : ℕ) (i : Fin 5) : (w392162 ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    w061632 (w392162 ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := w578144 j i
  have h2 := w746818 ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem w637086 (n : ℕ) (p : w028937) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem w759736 (μ T c : ℕ) : w689164 (w220509 μ T c) (2 * μ + 3) 2 := by
  unfold w220509
  refine w863222 (w570680 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (w157098 _ _ fun i _ => w157098 _ _ fun j hj => ?_)
  refine w048082 _ _ _ _ ((w637086 _ _).trans ((w638167 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem w859161 (μ T c : ℕ) : w689164 (w220509 μ T c) (2 * T) 0 := by
  unfold w220509
  refine w863222 (w570680 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (w157098 _ _ fun i _ => w157098 _ _ fun j hj => ?_)
  refine w048082 _ _ _ _ ((w637086 _ _).trans ((w638167 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem w919990 (p : w028937) (m : ℕ) : w153357 (Polynomial.C p * Polynomial.X ^ m) ≤ w061632 p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact w821143 _ _

theorem w134793 (μ T c : ℕ) :
    w153357 (w220509 μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold w220509
  set w488775 := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : w061632 (C ((μ.factorial * T.factorial : ℕ) : ℤ) : w028937) ≤ w488775 := by
    refine (w329629 _).trans ?_
    simp only [Int.natAbs_natCast, w488775]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have w220495 : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      w153357 (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        w392162 ((D ℤ)^[j] (X (w733392.M.w645909 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ w488775 := by
    intro i j hj
    have w415066 : j < T := (Finset.mem_Ioo.1 hj).2
    refine (w919990 _ _).trans ((w311333 _ _).trans ?_)
    refine Nat.mul_le_mul ((w329629 _).trans ?_) ((w638167 j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) w415066.le
  refine (w378375 _ _).trans ?_
  refine (Nat.add_le_add ((w185874 _).trans hc0) ((w926822 _ _).trans (Finset.sum_le_sum fun i _ =>
    (w926822 _ _).trans (Finset.sum_le_sum (w220495 i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem w947426 (p : w028937) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem w390552 (p : w028937) (n : ℕ) : w061632 (p * C ((n : ℕ) : ℤ)) ≤ w061632 p * n :=
  (w311333 _ _).trans (Nat.mul_le_mul le_rfl ((w329629 _).trans (by simp)))

theorem w627842 (p : w028937) (n : ℕ) : w061632 (C ((n : ℕ) : ℤ) * p) ≤ n * w061632 p :=
  (w311333 _ _).trans (Nat.mul_le_mul ((w329629 _).trans (by simp)) le_rfl)

theorem w777048 (lam : Fin 10 → w028937) (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937)
    (a1 b dα w488982 w225860 w237790 : ℕ)
    (hX : w689164 (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ w488982) (hN : w689164 N w225860 0)
    (hP : ∀ n, (w728383.coeff n).totalDegree ≤ w237790) :
    w689164 (w371478 lam μ T' c N w728383 α β') (dα + w225860 + (w488982 + (w237790 + w728383.natDegree * a1))) b := by
  unfold w371478
  refine w863222 (w077221 (a' := dα + w225860 + (w488982 + (w237790 + w728383.natDegree * a1)))
    (w528744 (w570680 _ dα b ((w637086 _ _).trans hα)) (w077221 hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (w077221 (a' := dα + w225860 + (w488982 + (w237790 + w728383.natDegree * a1)))
    (w528744 (w570680 _ w488982 b hβ) (w157098 (a := w237790 + w728383.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ w728383.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact w077221 (w528744 (w570680 _ w237790 b ((w947426 _ _).trans (hP _))) (w105289 hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem w662319 (lam : Fin 10 → w028937) (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937) (P : ℕ)
    (hP1 : 1 ≤ P) (w940141 : w153357 (Polynomial.X * (w220509 μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    w153357 (w371478 lam μ T' c N w728383 α β') ≤ (T' + μ).factorial ^ w728383.natDegree * w061632 α * w153357 N +
      w061632 β' * ((∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n)) *
        (T' + μ).factorial ^ w728383.natDegree * P ^ w728383.natDegree) := by
  unfold w371478
  set k := w728383.natDegree
  set w292459 := (T' + μ).factorial
  refine (w378375 _ _).trans (Nat.add_le_add ((w690951 _ _).trans (Nat.mul_le_mul
    ((w185874 _).trans ((w311333 _ _).trans (Nat.mul_le_mul ((w329629 _).trans (by simp)) le_rfl)))
    le_rfl)) ((w690951 _ _).trans (Nat.mul_le_mul (w185874 _) ?_)))
  refine (w926822 _ _).trans ?_
  have w286934 : ∀ i ∈ Finset.range (k + 1), w292459 ^ (k - i) ≤ w292459 ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), w061632 (w728383.coeff (k - i)) * w292459 ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (w690951 _ _).trans (Nat.mul_le_mul ((w185874 _).trans ((w390552 _ _).trans
            (Nat.mul_le_mul le_rfl (w286934 i hi)))) ((w815376 _ _).trans ?_))
          exact (Nat.pow_le_pow_left w940141 i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => w061632 (w728383.coeff n)) (k + 1)

theorem w615222 (lam : Fin 10 → w028937) (M : ℕ) (hM : 1 ≤ M) (w605702 : ∀ i, w061632 (lam i) ≤ M)
    (μ T c : ℕ) :
    w153357 (Polynomial.X * (w220509 μ T c).map (bind₁ lam)) ≤ w153357 (w220509 μ T c) * M ^ (2 * T) := by
  refine (w690951 _ _).trans ?_
  refine (Nat.mul_le_mul w873395 le_rfl).trans ?_
  rw [one_mul]
  refine w385413 _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using w859161 μ T c n)
  refine ((w836432 (Fin 10) (Fin 10) a lam).1 M hM w605702).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end w733392.X.w026855
