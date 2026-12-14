import P.M47429
import P.M48751

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655
open w439130.w966260.w930355 (v721114)
open Fintype (card)

namespace w391450

theorem w693691 {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, w477261, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, w477261, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem w765690 {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem w078710 (a β : ℕ) : a + 2 ^ β ≤ w252182 a β := by
  unfold w252182
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem w602090 (hM : w967228) (a β : ℕ) : w252182 a β ≤ w442725 a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem w062201 (hM : w967228) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * w353121 (w442725 a β) 1 + w353121 (w442725 a β) 2 + w353121 (w442725 a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < v490912 (a ^ 2 + 1) (w442725 a β) :=
    (hM.1 _ _ (w442725 a β) (w442725 a β) le_rfl le_rfl).2.2.2.2.1
  have w004267 : w353121 (w442725 a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize w442725 a β = A at w004267 ⊢
  have h1 : 1000 ≤ w353121 A 1 := by simp [w353121]
  have h12 : w353121 A 1 ≤ w353121 A 4 := w220571 A (by norm_num)
  have w777271 : w353121 A 2 ≤ w353121 A 4 := w220571 A (by norm_num)
  have w147580 : w353121 A 1 ≤ w353121 A 5 := w220571 A (by norm_num)
  have w620640 : w353121 A 9 = w353121 A 4 * w353121 A 5 := by rw [← w609903]
  have hc : 2 * w353121 A 1 + w353121 A 2 + w353121 A 4 + 4 ≤ w353121 A 9 := by
    rw [w620640]; nlinarith [Nat.mul_le_mul_left (w353121 A 4) (h1.trans w147580)]
  calc L + 2 * w353121 A 1 + w353121 A 2 + w353121 A 4 + 3
      ≤ (2 * w353121 A 1 + w353121 A 2 + w353121 A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * w353121 A 1 + w353121 A 2 + w353121 A 4) hL]
    _ ≤ w353121 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ w004267

theorem w114807 {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := w366709 L₃
  have haS : a ≤ size L₃ := ha.trans (v986156 L₃)
  have w236181 : β ≤ size L₃ := hβ.trans (v986156 L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have w224482 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have w376869 : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (w224482 ▸ w666759 hD)
  have w158765 : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w158765 2)
          (Nat.pow_le_pow_right (by norm_num) w236181)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem w785592 {a n d β : ℕ} {J w900349 Λ' Λ : ℝ} (hnd : n + d ≤ a) (w513829 : 0 ≤ J) (w048902 : 0 ≤ w900349)
    (w160814 : w900349 ≤ J / (2 ^ (β + 3) * a ^ 2)) (w827815 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (w036682 : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (w900349 + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg w513829 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have w547309 : 0 ≤ W := div_nonneg w513829 hP.le
  have w734877 : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := w036682
  have hsum : w900349 + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [w827815, e2]; rw [w734877] at w160814; linarith
  have w022392 : 0 ≤ w900349 + Λ' + 2 * Λ + n := by
    rw [w827815, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (w900349 + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum w022392 (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg w513829 (by positivity); linarith

theorem w710232 {a β : ℕ} {T Q w688841 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * w688841 ≤ J) (hl : 1 / 2 ≤ w688841) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * w688841) + a) * 4 ≤ J := by
  have h1 : 2 * (T * w688841) + a ≤ (2 * T + 2 * a) * w688841 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * w688841 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * w688841) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * w688841) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * w688841) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * w688841 := by ring
    _ ≤ Q * w688841 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end w391450

open w391450 in
theorem w474405 : w391450 := by
  intro hB hR hM hRA hRoot w982678 w410011 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD w236722 hc
  have w262360 : 0 < L := hD.2.2.1
  have w207605 := w602090 hM a β
  have w645343 := w078710 a β
  have w885866 : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := w062201 (a := a) (β := β) hM w262360
  set A := w442725 a β with w948971
  set D := depth a β * L with w134855
  have hsA : 𝒢.s ≤ A := hD.1
  have w748681 : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have w492202 : card σ ≤ A := by have := hT.1; omega
  obtain ⟨w227209, w845670⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, w107972, w579418, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT w207605 hsA w748681 hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, w299862, hE⟩ := w982678 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD w236722
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst w107972
  have hR1 : 𝒢'.w131981 A X (L + w353121 A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((w845670 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := w220571 A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, w056814, w536022, hind, hrows, hrank, w030833, hA1, hP⟩ :=
    w410011 F σ (Fin r) 𝒢' A X (L + w353121 A 1) (v211985 R) ξ V hR1 w492202 (fun l => (hU.2 l).1) w579418
      hT.2.2.2.2
  have hbound : ∀ i, v992012 (size (L + w353121 A 1 + w353121 A 2)) (v211985 R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (v211985 R i) 0).1
      (by have := v986156 (L + w353121 A 1 + w353121 A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + w353121 A 1 + w353121 A 2) r s e (v211985 R) P (𝒢'.z.val ∘ ξ) V w056814 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 w030833 hA1 hP with
    w647923 | ⟨H, w152520, hHs, w387121⟩ | hcomp
  · left
    obtain ⟨H, w152520, w954584, w387121⟩ := w647923
    exact ⟨H, w152520, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (w666759 (by omega))) w954584, w387121⟩
  ·
    exfalso
    set L₃ := L + w353121 A 1 + w353121 A 2 + w353121 A 4 with w074652
    set w839467 := X ^ 2 ^ size (L₃ + w353121 A 1) with hXB
    have w873039 : X ^ 2 ^ size L₃ ≤ w839467 :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (w666759 (by omega)))
    have w413076 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have w908239 : X ≤ w839467 := (Nat.le_self_pow (by positivity) X).trans w873039
    have hy : ∀ i, 𝒢'.w799124 w839467 L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.w781718 hX1 w908239 (by omega) (hU.2 _).1
    have w564338 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A w839467 L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact w039982 (by omega)) hy (w920146 w413076 w873039 le_rfl hHs)
    have w528665 : 𝒢'.w131981 A w839467 (L₃ + w353121 A 1) 0 :=
      hRA F 𝒢 𝒢' ε A w839467 _ 0 hsurj
        ((w845670 A (L₃ + w353121 A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [w231645]; omega))
    have w961853 : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(w921950 𝒢'.z _ (fun i => (hy i).1) H).2]; exact w387121
    exact ((hR F 𝒢' A w839467 (L₃ + w353121 A 1)).2.2.2.2.1 _ w528665 hf).1 (w765690 hind w152520) w961853
  ·
    right
    have w530810 : (E * w536022).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E w536022 (isUnit_iff_ne_zero.mpr w299862), hrank]
    obtain ⟨I, hI⟩ := w693691 (E * w536022) w530810
    obtain ⟨N, w595136, w448075, w937357⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.w581994 𝒢'.D ξ = (E * w536022).submatrix I id * w056814 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at w937357
    have w823810 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have w345303 : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have w632629 : 0 ≤ J := le_trans (by positivity) w227209
    have w083233 := w114807 (a := a) (β := β) (L₃ := L + w353121 A 1 + w353121 A 2 + w353121 A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + w353121 A 1 + w353121 A 2 + w353121 A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast w083233
    have w036682 := w710232 (a := a) (β := β) hcast w227209 w345303
    unfold w289413
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + w353121 A 1 + w353121 A 2 + w353121 A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V w056814 ((E * w536022).submatrix I id) w595136
      (mul_nonneg (pow_nonneg zero_le_two _) w823810)
      (div_nonneg w632629 (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) w030833 hI hcomp w937357
      a' b' ha' hb').trans ?_
    gcongr
    exact w785592 (by have := hT.1; omega) w632629 (Real.log_natCast_nonneg N) w448075 rfl
      (mul_nonneg (pow_nonneg zero_le_two _) w823810) w036682

end w439130.V.w121505
