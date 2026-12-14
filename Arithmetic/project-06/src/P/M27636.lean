module
public import P.M67427
public import P.M02678
public import P.M37300
public import P.M27164

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V w439130.V.w618655 w439130.V.w564828
open Fintype (card)

namespace w443164
open w997786

theorem w701058 {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * w353121 a k ≤ w353121 a' 11 * L := by
  have h1 : w353121 a k ≤ w353121 a' 10 := w874242 ha hk
  have h2 : w353121 a' 11 = 1000 * (a' + 1) * w353121 a' 10 := w441069 a' 10
  have h3 : 1 ≤ w353121 a' 10 := w859535 a' 10
  have h4 : 3 * w353121 a' 10 ≤ w353121 a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem w127849 {a' L : ℕ} (hL : 1 ≤ L) : w353121 a' 9 * (L + w353121 a' 1) ≤ w353121 a' 11 * L := by
  have h1 : w353121 a' 9 * w353121 a' 1 = w353121 a' 10 := (w609903 a' 9 1).symm
  have h2 : w353121 a' 11 = 1000 * (a' + 1) * w353121 a' 10 := w441069 a' 10
  have h3 : w353121 a' 9 ≤ w353121 a' 10 := w220571 a' (by norm_num)
  have h4 : 2 * w353121 a' 10 ≤ w353121 a' 11 := by rw [h2]; nlinarith [w859535 a' 10]
  nlinarith

theorem w688582 {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + w353121 a' 6) + 4 * a') ≤ 2 ^ size (w353121 a' 11 * L) := by
  set P := L + w353121 a' 6 with w799076
  have hP2 : 2 ≤ P := by have := w859535 a' 6; omega
  have hPL : P + 1 ≤ w353121 a' 11 * L := by
    have := w701058 (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := w859535 a' 6
    omega
  set Q := 2 ^ P with w880091
  have w943554 : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have w403273 : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have w694113 : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) w694113
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have w354342 : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := w403273
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (w353121 a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, w880091, pow_succ]; ring_nf
    rw [← this]; exact w666759 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) w354342
    _ ≤ 2 ^ size (w353121 a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem w572726 (r a : ℕ) : 6 ≤ w314825 r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ w314825 r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem w651234 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold v294081.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem w910200 {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem w136969 {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem w708186 (hR : w311652) (w149453 : w573378) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.w131981 a X L 2) (h2' : 𝒢.w131981 a X (L + w353121 a 2) 2)
    (hf : 𝒢.v502187 a X L f) (hD : LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.w799124 X (L + w353121 a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (w836189 hR 𝒢 hX).2 i j)
  have hrank := (w149453 ℚ 𝒢 a X (L + w353121 a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem w078421 (hR : w311652) (w149453 : w573378) (w241891 : w017817)
    (hC : w397723) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.w131981 a X L 2) (h2' : 𝒢.w131981 a X (L + w353121 a 2) 2)
    (h3 : 𝒢.w131981 a X L 3) (hf : 𝒢.v502187 a X L f) (hD : LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row)
    (hb : 𝒢.v185676 X L v u) (hr : r ≤ a) (hn : n ≤ a) (w083319 : w693344 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.w799124 X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : w779523 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.w581994 u y).row := by
  have ht : 𝒢.v502187 a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have w573381 : 𝒢.v810589 X L v := w736362 hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := w241891 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht w573381 w083319
  dsimp only at hP
  have w637352 := hP.2.2.2.2.1
  have w846707 : ∀ k, f (I k) ≠ 0 := fun k => w651234 _ (ht.2 k).2
  have w039126 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := w637352 i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, w846707]
  have w333903 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [w910200]
    simp [(hy k).2]
  have w225853 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have w641150 : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, w432456⟩ := halg l
      exact w371021 hC y (f ∘ I) (fun i => ∑ b, P i b • v b) w039126 w333903 G hG (f l) w432456 d hdy hdt
    have w579418 := (Fintype.linearIndependent_iff.1 (w708186 hR w149453 f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [w910200, Derivation.smul_apply, smul_eq_mul, w641150 l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact w181630 hR 𝒢 d w579418
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have w681325 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [w910200, Finset.sum_apply, Matrix.row] using this
    have hd := w225853 ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [w681325 k, w333903])
      (fun k => by
        have hk := fun i => w637352 i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, w910200 Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (w846707 k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have w895817 := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact w895817 (Sum.inr b)
  have w953651 : ∀ b k, 𝒢.w799124 X (L + w353121 a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (w149453 ℚ 𝒢 a X (L + w353121 a 2) h2').1 β (Fin n) _ (by simpa using hn) w953651
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem w881998 {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (w513829 : T * Real.log X ≤ J) : 1 ≤ J := by
  have w345303 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have w203211 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem w890051 {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (w535100 : a ≤ g)
    (hg : 1 ≤ g) (w513829 : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have w667311 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w535100 (by linarith)) (by linarith)
    have w694113 : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem w099981 {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (w504046 : g ^ 4 ≤ a') (w513829 : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans w504046) w513829
  linarith

theorem w032824 {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (w814361 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (w351366 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have w513829 : 0 ≤ J := le_trans (by positivity) w351366
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS w814361
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem w928147 {a' : ℕ} {J lx w785456 T : ℝ} (w246520 : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * w785456 + 4 * a') ≤ T) (w513829 : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (w785456 * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have w203211 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w232948 : 0 ≤ lx := by linarith
  have w826553 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (w785456 * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * w785456 + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (w785456 * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * w785456 + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * w785456 + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT w232948
    _ ≤ J := w513829

theorem w942303 {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end w443164

theorem w953024 : w443164 := by
  intro hP hB hR w149453 w241891 hC hM w257914 w842046 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka w718680 w845670 w214268 halg w169087
  obtain ⟨w378092, w623903, hb, -⟩ := w214268
  obtain ⟨I, n, y, w083319, hna, hy, hyh, w745425⟩ := halg
  have w861954 : 𝒢.s ≤ a' := w845670.1
  have w437825 : a' ≤ L := w845670.2.1
  have w262360 : 0 < L := w845670.2.2.1
  have hX : 2 ≤ X := w845670.2.2.2.1
  have w351796 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J w845670
  have w616628 : 𝒢.s ≤ card ι := by
    have := w623903.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := w616628.trans w378092.1.1
  have w535100 : a ≤ w314825 r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have w444282 : 6 ≤ w314825 r a := w443164.w572726 r a
  have hg2 : w314825 r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans w718680
  have w854799 : w314825 r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans w718680
  have h2g : 2 * w314825 r a ≤ a' := by
    have : 2 * w314825 r a ≤ w314825 r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have w988971 : a ≤ a' := w535100.trans w854799
  have w336114 : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have w043364 : 𝒢.w131981 a X L 2 := (w351796.2 a L 0 hsa (w988971.trans w437825) w262360).2.1 2
    (by have := w443164.w701058 (k := 2) w988971 (by norm_num) w262360; omega)
  have w660723 : 𝒢.w131981 a X (L + w353121 a 2) 2 := (w351796.2 a (L + w353121 a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := w443164.w701058 (k := 2) w988971 (by norm_num) w262360; omega)
  have w870891 : 𝒢.w131981 a X L 3 := (w351796.2 a L 0 hsa (w988971.trans w437825) w262360).2.1 3
    (by have := w443164.w701058 (k := 3) w988971 (by norm_num) w262360; omega)
  have w540849 : 𝒢.w131981 a' X L 6 := (w351796.2 a' L 0 w861954 w437825 w262360).2.1 6
    (by have := w443164.w701058 (k := 6) (le_refl a') (by norm_num) w262360; omega)
  have hrows := w443164.w078421 hR w149453 w241891 hC f v u I y hX w043364 w660723 w870891 w378092.1 w623903 hb hr hna
    w083319 hy w745425
  obtain ⟨N, τ, w734074⟩ := w257914 ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa w540849 w378092.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) w083319 hrows w745425
  dsimp only at w734074
  obtain ⟨hτ, w459090, w143480, hlifts⟩ := w734074
  have hM1 : 1 ≤ X ^ size (L + w353121 a' 6) := Nat.one_le_pow _ _ (by omega)
  have w166839 := w443164.w452329 (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.w581994 v f) (𝒢.w581994 u f)
    (𝒢.w581994 u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (w443164.w694211 a' (X ^ size (L + w353121 a' 6)))
    (w443164.w194093 a' _ hM1) (w443164.w439180 a' _)
    (fun w c hc => w443164.w457066 hP hB hM1 f _ v u (fun l => (w378092.1.2 l).2)
      (fun l => (w459090.2 l).2) hlifts w c hc) w169087
  have hJ1 : 1 ≤ J := by
    refine w443164.w881998 hX ?_ w351796.1
    have : 2 ≤ 2 ^ size (w353121 a' 11 * L) :=
      Nat.le_self_pow (by have := w997786.w366709 (w353121 a' 11 * L); omega) 2
    exact_mod_cast this
  have w244452 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have w313712 : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (w314825 r a : ℝ) ^ 2 * J := by
      intro l
      rw [(w443164.w921950 𝒢.z y hyA (τ l)).2]
      exact w443164.w890051 (w443164.w240756 (hτ l) _) hyh (by exact_mod_cast w535100)
        (by exact_mod_cast (by omega : 1 ≤ w314825 r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (w314825 r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => w313712 l
      _ = N * (3 * (w314825 r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := w443164.w099981 (by exact_mod_cast (by simpa using w459090.1 : N ≤ 2 * w314825 r a))
          (by exact_mod_cast w444282) (by exact_mod_cast w718680) (by linarith only [hJ1])
  have hgate := w842046 𝒢 a' X (L + w353121 a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((w351796.2 a' (L + w353121 a' 1) _ w861954 (by omega) (by omega)).1 (w443164.w127849 w262360))
    ⟨w997786.v339674 (by omega) h2g le_rfl le_rfl w459090, w244452⟩
    ⟨w997786.w698232 (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => w443164.w136969 (v i) y (fun k => (hy k).2 i) (τ l)) w143480
  apply hgate
  refine w443164.w764538 ?_ w166839
  have w351366 := w443164.w928147 (a' := a') (J := J) (lx := Real.log X) (w785456 := size (L + w353121 a' 6))
    (T := ((2 ^ size (w353121 a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast w336114) (by exact_mod_cast w443164.w688582 w336114 w437825) w351796.1
  have w260099 : Real.log ((X ^ size (L + w353121 a' 6) : ℕ) : ℝ) = size (L + w353121 a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← w260099] at w351366
  have hB0 := w443164.w942303 hM1 a'
  exact w443164.w032824 (by exact_mod_cast hk) (by exact_mod_cast hka.trans w988971) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (w443164.w439368 a' _ hM1) hB0 w351366

end w439130.V.w121505
