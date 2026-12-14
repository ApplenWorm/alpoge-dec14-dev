import P.M64966
import P.M83699

namespace w439130.w906888
open scoped InnerProductSpace
open InnerProductSpace Submodule

private lemma w532900 (g : ℝ) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → ∑ l ∈ Finset.range (m + 1), w l ≤ g * ((m : ℝ) + 1) * harmonic m := by
  intro m
  induction m with
  | zero => intro _; simpa [harmonic_zero] using h0
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr ⊢
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * ((m : ℝ) + 1 + 1) * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹)) =
        ((m : ℝ) + 1 + 1) * (g * ((m : ℝ) + 1) * harmonic m + g) := by
      field_simp
    have w304552 : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 := by positivity
    have key := mul_le_mul_of_nonneg_left hS w304552
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

private lemma w052865 (g : ℝ) (hg : 0 ≤ g) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤
        ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → w m ≤ g * (1 + harmonic m) := by
  intro m hm
  cases m with
  | zero => simpa [harmonic_zero] using h0.trans hg
  | succ m =>
    have hS := w532900 g w n h0 hrec m (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * (1 + ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹))) =
        ((m : ℝ) + 1 + 1) * g + g * ((m : ℝ) + 1) * harmonic m := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith

theorem w594843 : w498708 := by
  intro E _ _ d b hb w881811 i j hij
  set x : ℕ → ℝ := fun k => if h : k < d then Real.log ‖gramSchmidt ℝ b ⟨k, h⟩‖ else 0 with hx
  have hpos : ∀ k, 0 < ‖gramSchmidt ℝ b k‖ := fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k hb)
  have hxk : ∀ k : Fin d, x k = Real.log ‖gramSchmidt ℝ b k‖ := fun k => by simp [hx, k.isLt]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  set g := Real.log d / 2 with hg
  have hg0 : 0 ≤ g := by have := Real.log_nonneg hd; positivity
  have w340144 : ∀ k : Fin d, k ≤ j → ((((j : ℕ) - k + 1 : ℕ) : ℝ)) * x k ≤
      (((j : ℕ) - k + 1 : ℕ) : ℝ) * g + ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
    intro k hk
    have h := w140049 b hb w881811 k j hk
    have hM : (0 : ℝ) < (((j : ℕ) - k + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_log (pow_pos (hpos k) _) h
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hM) _).ne' (Finset.prod_pos fun l _ => hpos l).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt hM.le,
      Real.log_prod fun l _ => (hpos l).ne'] at hl
    have hsum : ∑ l ∈ Finset.Icc k j, Real.log ‖gramSchmidt ℝ b l‖ = ∑ l ∈ Finset.Icc (k : ℕ) j,
        x l := by
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simp [hxk]
    have w588167 : Real.log (((j : ℕ) - k + 1 : ℕ) : ℝ) / 2 ≤ g := by
      have : (((j : ℕ) - k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : (j : ℕ) - k + 1 ≤ d)
      have := Real.log_le_log hM this
      rw [hg]; linarith
    rw [hsum] at hl
    rw [hxk k]
    push_cast at hl w588167 ⊢
    nlinarith [mul_le_mul_of_nonneg_left w588167 hM.le]
  set w : ℕ → ℝ := fun m => x ((j : ℕ) - m) - x j with hw
  have hrec : ∀ m, m < (j : ℕ) + 1 → ((m : ℝ) + 1) * w m ≤
      ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l := by
    intro m hm
    have hk := w340144 ⟨(j : ℕ) - m, by omega⟩ (by rw [Fin.le_def]; simp)
    have e1 : (j : ℕ) - ((j : ℕ) - m) + 1 = m + 1 := by omega
    simp only [e1] at hk
    have e2 : ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) = ∑ l ∈ Finset.Icc ((j : ℕ) - m) j,
        x l := by
      refine Finset.sum_nbij' (fun l => (j : ℕ) - l) (fun k => (j : ℕ) - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range] at hl; omega
      · intro l hl; simp only [Finset.mem_Icc] at hl; omega
      · intro l _; rfl
    have w694113 : ∑ l ∈ Finset.range (m + 1), w l = ∑ l ∈ Finset.range (m + 1),
        x ((j : ℕ) - l) - (m + 1) * x j := by
      simp [hw, Finset.sum_sub_distrib]
    have w033666 : w m = x ((j : ℕ) - m) - x j := rfl
    rw [w694113, e2, w033666]
    push_cast at hk
    nlinarith
  have h0 : w 0 ≤ 0 := by simp [hw]
  have hij' : (j : ℕ) - ((j : ℕ) - i) = i := by have := Fin.le_def.1 hij; omega
  have w137697 := w052865 g hg0 w ((j : ℕ) + 1) h0 hrec ((j : ℕ) - i) (by omega)
  have hH := harmonic_le_one_add_log ((j : ℕ) - i)
  have w463900 : Real.log (((j : ℕ) - i : ℕ) : ℝ) ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with h | h
    · rw [h]; simpa using Real.log_nonneg hd
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : (j : ℕ) - i ≤ d))
  have w211387 : x i - x j ≤ Real.log d * (1 + Real.log d / 2) := by
    have e : w ((j : ℕ) - i) = x i - x j := by simp [hw, hij']
    rw [← e]
    calc w ((j : ℕ) - i) ≤ g * (1 + harmonic ((j : ℕ) - i)) := w137697
      _ ≤ g * (2 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ hg0; linarith
      _ = Real.log d * (1 + Real.log d / 2) := by rw [hg]; ring
  rw [hxk i, hxk j] at w211387
  calc ‖gramSchmidt ℝ b i‖ = Real.exp (Real.log ‖gramSchmidt ℝ b i‖) := (Real.exp_log (hpos i)).symm
    _ ≤ Real.exp (Real.log d * (1 + Real.log d / 2) + Real.log ‖gramSchmidt ℝ b j‖) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖gramSchmidt ℝ b j‖ := by
        rw [Real.exp_add, Real.exp_log (hpos j)]

end w439130.w906888

namespace w439130.w906888
open Matrix

private lemma w171669 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ}
    {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma w898246 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : w280743 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma w895759 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (h : w280743 U) :
    w280743 (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma w562299 {d : ℕ} : w280743 (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

private lemma w124425 (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, w280743 N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
        w280743 U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | w579870
    · exact ⟨1, w562299, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, w562299, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | w579870
    · exact ⟨1, w562299, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, w948971⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A =
        N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, w332491⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B =
        N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, w517777⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C =
        N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : w280743 A := by
      subst w948971
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : w280743 B := by
      subst w332491
      exact ⟨fun i => hN.1 _, fun i j hij =>
          hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have w975702 : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [w948971]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply,
              finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [w517777]
        · simp [w332491]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, w402479⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, w452995⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← w402479] at hT₁
    rw [← w452995] at hT₂
    have w800877 : IsUnit T₁.det := by
      rw [w402479, det_mul, w898246 (w895759 hU₁),
        w898246 hA]
      simp
    have w271065 : IsUnit T₂.det := by
      rw [w452995, det_mul, w898246 (w895759 hU₂),
        w898246 hB]
      simp
    obtain ⟨Y, w850221⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, w591657⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) :=
        ⟨_, rfl⟩
    obtain ⟨Z, w508491⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have w512847 : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [w508491, w591657]
      rw [h']
      linarith
    obtain ⟨V, w885043⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V =
        fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) =
        W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have w085086 : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map
        (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [w508491, Matrix.add_mul, w850221, Matrix.mul_assoc (U₂.map Int.cast * C),
          nonsing_inv_mul _ w800877,
        Matrix.mul_one, w402479, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [w885043, fromBlocks_map, hWU, fromBlocks_multiply, w085086, w402479, w452995]
      simp
    obtain ⟨X, w836095⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [w836095, fromBlocks_multiply, nonsing_inv_mul _ w800877, nonsing_inv_mul _ w271065,
          Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have w110546 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast w579870
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have w462571 : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans
          (pow_le_pow_right₀ w110546 (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact w462571
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact w462571
    obtain ⟨hla, w771293, w650340⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, w900953, w618741⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [w836095] using (hT₁ p q).2.trans hla⟩
      · simpa [w836095] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(w171669 w512847 (fun l j => (hT₁ l j).1) p q).trans w650340, ?_⟩
        simp only [w836095, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (w171669 (fun i l => (hT₂ i l).2) w512847 p q).trans w900953
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [w836095] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [w885043, hU₁.1 p]
        · simp [w885043, hU₂.1 p]
      have w305320 : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [w885043, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [w885043]
        · have := q.isLt
          omega
        · simp [w885043, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => w305320 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, w975702, submatrix_mul_equiv, hT, inv_submatrix_equiv,
          inv_eq_left_inv hX]
      exact hbound _ _

theorem w168196 : w536486 := fun d N hN =>
  w124425 (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end w439130.w906888

namespace w439130.w906888
open InnerProductSpace Matrix
open scoped InnerProductSpace

private lemma w439978 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (h : w280743 N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

theorem w318517 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, w280743 U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b j‖ / g := by
  classical
  have w354342 := gramSchmidt_def'' ℝ b
  have w118788 : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 :=
    fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at w354342 w118788 hG hg'
  have w022898 : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, w902749⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : w280743 N :=
    ⟨fun i => by simp [w902749], fun i k hik => by simp [w902749, hik.ne', not_lt.mpr hik.le]⟩
  have w369194 : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k =
        (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [w902749, h, h.ne]
      · simp [w902749]
      · simp [w902749, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [w354342 i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, w623420⟩ := w168196 d N hN
  obtain ⟨M, w357003⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← w357003] at w623420
  have w590399 : IsUnit M.det := by
    rw [w357003, det_mul, w439978 hN,
      w439978 (⟨fun i => by simp [hU.1 i],
          fun i j hij => by simp [hU.2 i j hij]⟩ :
        w280743 (U.map (Int.cast : ℤ → ℝ)))]
    simp
  have w908846 : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ k, M i k • e k := by
    intro i
    simp only [w369194, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, w357003, Matrix.mul_apply]
    simp
  refine ⟨U, hU, fun i => ?_, fun c i => ?_⟩
  · rw [w908846 i]
    calc ‖∑ k, M i k • e k‖ ≤ ∑ k, ‖M i k • e k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (d : ℝ) ^ Nat.clog 2 d * G := by
        gcongr with k
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (w623420 i k).1 (hG k) (norm_nonneg _) (by positivity)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * G := by simp [mul_assoc]
  · simp only [w908846]
    obtain ⟨x, w099048⟩ : ∃ x, x = ∑ k, c k • ∑ l, M k l • e l := ⟨_, rfl⟩
    rw [← w099048]
    obtain ⟨t, w709570⟩ : ∃ t, t = c ᵥ* M := ⟨_, rfl⟩
    have hx : x = ∑ l, t l • e l := by
      rw [w099048]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, w709570]
      simp [Matrix.vecMul, dotProduct]
    have ht : ∀ l, |t l| ≤ ‖x‖ / g := by
      intro l
      have hinner : ⟪e l, x⟫_ℝ = t l * ‖e l‖ ^ 2 := by
        rw [hx, inner_sum, Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        · intro m _ hml
          rw [real_inner_smul_right, w118788 l m (Ne.symm hml), mul_zero]
        · simp
      have h1 := abs_real_inner_le_norm (e l) x
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖e l‖)] at h1
      have h2 : |t l| * ‖e l‖ ≤ ‖x‖ := by
        have h3 : |t l| * ‖e l‖ * ‖e l‖ ≤ ‖x‖ * ‖e l‖ := by nlinarith
        exact le_of_mul_le_mul_right h3 (w022898 l)
      rw [le_div_iff₀ hg]
      exact (mul_le_mul_of_nonneg_left (hg' l) (abs_nonneg _)).trans h2
    have hc : c = t ᵥ* M⁻¹ := by
      rw [w709570, vecMul_vecMul, mul_nonsing_inv _ w590399, vecMul_one]
    rw [show c i = (t ᵥ* M⁻¹) i from congrFun hc i]
    calc |(t ᵥ* M⁻¹) i| ≤ ∑ l, |t l * M⁻¹ l i| := by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, ‖x‖ / g * (d : ℝ) ^ Nat.clog 2 d := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (ht l) (w623420 l i).2 (abs_nonneg _) (div_nonneg (norm_nonneg _) hg.le)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * ‖x‖ / g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end w439130.w906888
