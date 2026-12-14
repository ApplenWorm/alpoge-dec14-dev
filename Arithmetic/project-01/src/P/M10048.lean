import Mathlib
import P.M44476
import P.M72770
import P.M95921
import P.M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open MvPolynomial w733392.G w733392.E

theorem w971683 (f g : w028937) : w061632 (f + g) ≤ w061632 f + w061632 g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := w527606 (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem w175681 (f : w028937) : w061632 (-f) = w061632 f := by
  unfold w061632
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem w771557 (f g : w028937) : w061632 (f - g) ≤ w061632 f + w061632 g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := w971683 f (-g)
  rw [← sub_eq_add_neg, w175681, totalDegree_neg] at h
  exact h

theorem w625244 (f : w028937) (n : ℕ) : w061632 (f ^ n) ≤ w061632 f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold w061632
    rw [show (1 : w028937) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := w751437 (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem w356629 (a : ℤ) : w061632 (C a : w028937) ≤ a.natAbs := by
  classical
  unfold w061632
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem w939947 (i : Fin 10) : w061632 (X i : w028937) ≤ 1 := by
  classical
  unfold w061632
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem w195211 (a : ℤ) (f : w028937) : w061632 (C a * f) ≤ a.natAbs * w061632 f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := w751437 (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (w356629 a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem w062062 : w061632 w085355 ≤ 2 ∧ w085355.totalDegree ≤ 1 := by
  unfold w085355
  have h := w771557 (w827330 0) (w171756 0)
  have h1 := w939947 (Fin.natAdd 5 (0 : Fin 5))
  have h2 := w939947 (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [w827330, w171756] at *; omega
  · simp [w827330, w171756, totalDegree_X]

theorem w527483 (g : Y) : w061632 (bind₁ w171756 g) ≤ w061632 g ∧
    (bind₁ w171756 g).totalDegree ≤ g.totalDegree := by
  have h := w836432 (Fin 5) (Fin 10) g w171756
  refine ⟨?_, h.2 (fun i => by simp [w171756, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => w939947 _)
  simpa using this

theorem w740673 {ι : Type} (s : Finset ι) (f : ι → w028937) (B D : ℕ)
    (hB : ∀ i ∈ s, w061632 (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    w061632 (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := w527606 (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, w061632 (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def w253276 (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem w834613 (μ : ℕ) (i : Fin 5) : w061632 (w022117 μ i) ≤ (μ + 2) * w253276 μ ∧
    (w022117 μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have w220495 : ∀ j ∈ Finset.range (μ + 1),
      w061632 (((μ.factorial / j.factorial : ℕ) : w028937) * bind₁ w171756 ((D ℤ)^[j] (X i)) *
        (w827330 0 - w171756 0) ^ j) ≤ w253276 μ ∧
      (((μ.factorial / j.factorial : ℕ) : w028937) * bind₁ w171756 ((D ℤ)^[j] (X i)) *
        (w827330 0 - w171756 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have w475282 : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := w578144 j i
    have hY := w527483 ((D ℤ)^[j] (X i))
    have ht := w625244 (w827330 0 - w171756 0) j
    have w846707 := w062062
    simp only [w085355] at w846707
    have hC := w195211 ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ w171756 ((D ℤ)^[j] (X i)))
    have hm := w751437 (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ w171756 ((D ℤ)^[j] (X i))) ((w827330 0 - w171756 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : w028937) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold w253276
      have h1 : w061632 (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ w171756 ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) w475282
      have h2 : w061632 ((w827330 0 - w171756 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left w846707.1 j).trans (Nat.pow_le_pow_right (by omega) w475282))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (w827330 0 - w171756 0).totalDegree ≤ j := by
        have := w846707.2; nlinarith
      omega
  have hs := w740673 (Finset.range (μ + 1)) _ (w253276 μ) (3 * μ + 1) (fun j hj => (w220495 j hj).1)
    (fun j hj => (w220495 j hj).2)
  have hq : w061632 ((μ.factorial : w028937) * w827330 i) ≤ μ ^ μ ∧
      ((μ.factorial : w028937) * w827330 i).totalDegree ≤ 1 := by
    have e : (μ.factorial : w028937) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := w195211 ((μ.factorial : ℕ) : ℤ) (w827330 i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [w827330, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := w939947 (Fin.natAdd 5 i)
    calc μ.factorial * w061632 (w827330 i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := w771557 ((μ.factorial : w028937) * w827330 i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : w028937) * bind₁ w171756 ((D ℤ)^[j] (X i)) *
      (w827330 0 - w171756 0) ^ j)
  unfold w022117
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ w253276 μ := by
    unfold w253276
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem w777491 (μ c : ℕ) : w061632 (w543063 μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * w253276 μ)) ∧
    (w543063 μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := w625244 w085355 (μ + 1)
  have w846707 := w062062
  have h1 := w195211 (μ.factorial : ℤ) (w085355 ^ (μ + 1))
  have w623877 : w061632 (C (μ.factorial : ℤ) * w085355 ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * w085355 ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left w846707.1 _))
    · have := w846707.2; nlinarith
  have hs := w740673 (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * w022117 μ (w733392.M.w645909 i))
    ((c + 1) ^ 3 * ((μ + 2) * w253276 μ)) (3 * μ + 1) (fun i _ => by
      have h := w195211 ((c : ℤ) ^ (i.val + 1)) (w022117 μ (w733392.M.w645909 i))
      have hg := w834613 μ (w733392.M.w645909 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (w195211 _ _).2.trans (w834613 μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := w971683 (C (μ.factorial : ℤ) * w085355 ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * w022117 μ (w733392.M.w645909 i))
  unfold w543063
  exact ⟨h.1.trans (Nat.add_le_add w623877.1 hs.1), h.2.trans (max_le w623877.2 hs.2)⟩

theorem w756236 {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem w320324 {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem w703770 {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem w185161 (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * w253276 (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have w469865 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have w556912 : d * d ^ 28 = d ^ 29 := by ring
  have w487684 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w223204 : 1024 * d ≤ d ^ 2 := by nlinarith
  have w809874 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := w320324 w469865 28
  have w256839 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := w320324 hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← w556912]; ring
  have w715732 : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have w227448 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (w320324 w715732 _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← w556912]; ring
  have w787839 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) w809874
  have w137398 : w253276 (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold w253276
    refine (w756236 (w756236 w256839 w227448) w787839).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have w989617 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have w777271 : d ^ 24 ≤ 2 ^ (d * 24) := w320324 w469865 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (w320324 h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := w703770 (a := 2) (by norm_num) (by nlinarith)
  have w522194 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * w253276 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (w756236 h3 (w756236 hc1 (w756236 w989617 w137398))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have w623877 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (w756236 w256839 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * w253276 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add w623877 w522194
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have w248974 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [w248974]; nlinarith

theorem w999253 (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → w028937)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ w061632 (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (w085355 ^ w543874 δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      w061632 (bind₁ lam (w085355 ^ w543874 δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (w543063 (w543874 δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      w061632 (bind₁ lam (w543063 (w543874 δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := w836432 (Fin 10) (Fin 10) (w085355 ^ w543874 δ) lam
  have w401429 := w836432 (Fin 10) (Fin 10) (w543063 (w543874 δ) c) lam
  have ht := w625244 w085355 (w543874 δ)
  have w846707 := w062062
  have w573381 := w777491 (w543874 δ) c
  have w865778 := w185161 δ c hδ hc
  unfold w543874 at *
  have w960084 : (w085355 ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := w846707.2; nlinarith [ht.2]
  have w717103 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have w809874 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have w572148 : δ ^ 31 = δ * δ ^ 30 := by ring
  have w248974 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have w687945 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 w717103).trans (w960084.trans w809874), ?_, (w401429.2 w717103).trans w573381.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : w061632 (w085355 ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left w846707.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (w085355 ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ w960084)
    refine (w756236 h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← w248974, w572148]
    have w860464 : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (w401429.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (w543063 (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ w573381.2)
    refine (w756236 (w573381.1.trans w865778) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have w977972 : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [w248974]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [w572148, w977972]; omega

end w733392.X.w453161
