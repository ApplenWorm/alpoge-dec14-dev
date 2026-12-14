import P.M33178

section

open scoped BigOperators
noncomputable section
namespace w403962.w820376.w552837
open w439130 MvPolynomial NumberField

private lemma w622896 (d : ℕ) : 6 ≤ w006416 d := by
  unfold w006416
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma w838026 (d : ℕ) : 16 * d ^ 2 ≤ w006416 d := by
  unfold w006416
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma w751578 (d : ℕ) : w006416 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold w006416
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma w643724 (d L : ℕ) :
    4 * (w006416 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : w006416 d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := w751578 d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (w006416 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma w406376 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have w376869 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have w306891 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at w376869; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma w239210 (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ w476793 d n L ∧ 4 * (n + 2) * w006416 d ≤ w476793 d n L := by
  have hC := w622896 d
  unfold w476793 w289288
  have hA : w006416 d ≤ (w006416 d ^ 3 + 1) ^ 3 :=
    calc w006416 d ≤ w006416 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ w006416 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (w006416 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (w006416 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (w006416 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * w006416 d ≤ 10 ^ 12 * w006416 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * w006416 d)]
      _ ≤ 10 ^ 12 * (w006416 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma w451369 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma w276743 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma w130239 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma w920146 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : w759676.v721114 X b P) : w759676.v721114 X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma w345721 {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : w403962.w526300 H ≤ X ^ κ) : w439130.v023688 (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ w403962.w526300 H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold w439130.v023688
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma w727544 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma w745206 {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (w513829 : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have w413845 : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left w413845 hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have w234689 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma w455187 {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (w513829 : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have w203211 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have w777271 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma w152924 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (w632629 : 0 ≤ J) (w573381 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have w671926 : 0 ≤ A := le_trans (div_nonneg w632629 (by positivity)) w573381
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left w671926 hs1
  have w117673 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have w579527 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma w089903 {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (w220495 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (w513829 : 1 ≤ J) (hl : 0 ≤ l)
    (w618193 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have w646646 : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have w439582 : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := w727544 w618193 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := w220495 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at w646646
        exact mul_le_mul_of_nonneg_right w439582 w646646
    _ ≤ (C : ℝ) ^ 3 * J := w745206 hC' (by positivity) hD' w513829 (by linarith)

private lemma w587104 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (w459353 : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := w727544 w459353 hl hT

private lemma w437937 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma w562615 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, w808791 S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, w808791 S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold w808791
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, w437937]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma w545913 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (w808791 S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * w808791 S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, w808791 S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [w562615]
    _ = ∑ l, (∑ c, g c * w808791 S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem w870789 : w946554 := by
  intro w962639 w180920 w384468 w674590 w121071 w350212 w961347 d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL w677666 w422429
  have w312752 := w622896 d
  have w742565 := w838026 d
  have hbase := w643724 d L
  have w354342 := w406376 d L
  obtain ⟨w124704, w347418⟩ := w239210 d n L
  have hX1 : 1 ≤ X := by omega
  have w718289 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := w718289.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have w169478 : 1 ≤ 2 ^ 2 ^ w476793 d n L := Nat.one_le_two_pow
  have w336326 : (4 * (w006416 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ w476793 d n L :=
    calc (4 * (w006416 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ w354342)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ w476793 d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have w957993 : (m + 2) * 2 ^ 2 ^ w476793 d n L ≤ (m + 2) ^ 2 ^ 2 ^ w476793 d n L := by
    have := w451369 m (2 ^ 2 ^ w476793 d n L - 1)
    rwa [Nat.sub_add_cancel w169478] at this
  have w857782 : m * (4 * (w006416 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ w476793 d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) w336326) w957993
  have w544534 : 2 ^ 2 ^ w476793 d n L ≤ (m + 2) ^ 2 ^ 2 ^ w476793 d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) w957993
  have w944431 : 4 * (n + 2) * w006416 d ≤ (m + 2) ^ 2 ^ 2 ^ w476793 d n L :=
    le_trans (le_trans w347418 (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) w544534
  have w828013 : 4 * (w006416 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ w476793 d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (w336326.trans w544534))
    exact w276743 (by omega)
  have w764872 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have w087275 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have w632629 : 0 ≤ w351061.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) w764872) w422429
  obtain ⟨hJC, hJ1⟩ := w455187 w312752 w944431 w087275 w422429
  by_cases hz : ∃ i, S.v812463 i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact w169478, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [w439130.v023688, w632629]
  simp only [not_exists] at hz
  obtain ⟨S', w160903, w585416⟩ := w962639 X (2 ^ 2 ^ L) s r d (w759676.w913974 d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.v812463 (pderiv c P) * w011551 S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.v812463).toRingHom (w011551 S' i) with hw
  have w260358 : w534390 S' w := fun i => ⟨w585416 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (w585416 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, w169087⟩ := w350212 d
  rcases w180920 X _ (w006416 d) s r d N (w759676.w913974 d x₀) S' w ξ hX hsr hdb w260358 hξ with
      hrel | w833760
  ·
    obtain ⟨H, w152520, ⟨w403624, w079651⟩, w757326⟩ := hrel
    rw [← w160903]
    refine ⟨H, w152520, ⟨w403624.trans w336326, fun a => ?_⟩, w757326⟩
    exact w587104 (w345721 H a hX1 w079651) w857782 w764872 w422429
  ·
    have hG := w169087 F x₀ s (Matrix.of (w808791 S' w)) hd hx0 hx1
      (w545913 S' w) w833760
    have hnz : ∀ i, S'.v812463 i ≠ 0 := by rw [w160903]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', w971643, hρ, w083319, hx, htan, w326316, hxf, hxP⟩ :=
      w384468 X _ (w006416 d) s r d N (w759676.w913974 d x₀) S' w ξ hX hsr hdb w260358 hξ hnz
    have hle : w351061.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) - w006416 d :=
      w152924 hs w632629 w677666 hJC
    have hG' : w360535 x V (w351061.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine w121071 (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (w759676.w913974 d x₀) (ξ i) ≠ 0} =>
          aeval (w759676.w913974 d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (w759676.w913974 d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (w759676.w913974 d x₀) (pderiv l (ξ i)) * Matrix.of (w808791 S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have w220495 : ∀ l, Height.logHeight₁ (x l) ≤
        ((w006416 d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (w351061.ht x₀ + 1) +
          ((w006416 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, w513159, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact w674590 X _ _ d F x₀ P hd hX w513159 hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * w006416 d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := w089903 (fun l => Height.logHeight₁ (x l)) w220495 hcard
        (by omega) w742565 hJ1 w764872 w828013 w422429
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ w006416 d ^ 3 := by
      have : 2 * w006416 d ≤ w006416 d ^ 3 := w130239 (by omega)
      have h2 : s + r' ≤ 2 * w006416 d := by simpa using hcard
      omega
    have w694965 : ∀ i, w759676.v721114 X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨w920146 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) w354342)) (hρ i).1, (hρ i).2⟩
    have hrel := w961347 (w006416 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (w351061.ht x₀) hs hr' hsK hX w694965 w083319 hx htan w422429 hsum hG'
    have e : (fun i => x (.inl i)) = S.v812463 := funext fun i => (w326316 i).trans (congrFun w160903 i)
    rw [e] at hrel
    exact hrel

end w403962.w820376.w552837
