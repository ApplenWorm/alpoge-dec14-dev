module

public import P.M88078
public import P.M44532
public import P.M37242
public import P.M04192
public import P.M72737
public import P.M78555
public import P.M00309
public import P.M75269
public import P.M57916
public import P.M25131

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w617210 : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 →
    ∀ (p : v921748 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, w225675 (w962033 (ℓ i).1) ≤ o ∧ w225675 (w962033 (ℓ i).2) ≤ o) →
      (∀ i, w225675 (ℓ i).1 ≤ ρ / 2 ∧ w225675 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → w809109 ≤ Real.exp E →
      ∃ U : v232698 h p ℓ A ρ o, U.s.v725453 ≤ Real.exp (E ^ c₀ * c₀) ∧ U.v798222 (c₀ * w809109 * ρ ^ 2 * o) := by
  classical
  obtain ⟨w171972, w221389, hbc⟩ := w806347.w993851 (L := L)
  obtain ⟨c, hc, w725415⟩ := w806347.w241017 152 (10 ^ 30 * w171972) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h w809109 m0 hL p ι _ ℓ A R B ρ o E hA hρ ho w283694 w775088 hpr hℓ hE hι hR hB w120795 w499485 w521152 w412065
  obtain ⟨K, hK, w098709⟩ := w725415 E hE
  set G : ℝ := Real.exp E with w281082
  have w616420 : 7 ≤ G := w806347.w453663 hE
  have w736210 : 0 < G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w916902 : 100 ≤ w809109 := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have w669503 : G⁻¹ ≤ o := (inv_le_comm₀ ho w736210).mp w521152
  have w337119 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have w043897 : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ w417284; linarith
  set w779333 : ℝ := 2 * K * r' with w169742
  set w930011 : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.w866283 p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have w144534 : 0 ≤ w779333 := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * w779333 := le_add_of_nonneg_right (mul_nonneg hw0 w144534)
  set δ : ℝ := w930011 / (1 + w * w779333) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have w462273 : 0 < w930011 := inv_pos.mpr (mul_pos (by positivity) (pow_pos w736210 80))
  have w082940 : 0 < δ := div_pos w462273 (by linarith)
  have w601446 : δ ≤ w930011 := div_le_self w462273.le hden
  obtain ⟨w336326, w429160, w740289, w343674, w904983, -⟩ :=
    w806347.w993781 (K := K) w616420 hA' w120795 hδ1 w082940.le w601446 hκ
  have w235450 : δ ≤ o := w601446.trans (w343674.trans w669503)
  have w855776 : δ ≤ 1 := w601446.trans w904983
  set R₁ : ℝ := max R 1 with w797524
  set w912200 : ℝ := max B 0 with w790301
  set R' : ℝ := w809109 * R₁ with w670018
  set w260298 : ℝ := w912200 + R' * Real.log (2 * R' * (1 + w * w779333) / w930011) with w081617
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have w823810 : 0 ≤ Real.log (2 * R' * (1 + w * w779333) / w930011) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w462273]
    have h2 : 1 ≤ 2 * R' * (1 + w * w779333) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have w004316 : 0 ≤ w260298 := by
    have : 0 ≤ w912200 := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) w823810)
  obtain ⟨w336998, I₀, θ, w965683, w002545, w003906, w887369⟩ : ∃ (w336998 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset v642603) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * w809109 * o ∧ ∀ i,
        (w964890 I₀ (w336998 i).1 ∧ w964890 I₀ (w336998 i).2) ∧
        (h.IsRat (w336998 i).1 R' w260298 ∧ h.IsRat (w336998 i).2 R' w260298) ∧
        (o + dist (w336998 i).1 (ℓ i).1 ≤ θ ∧ o + dist (w336998 i).2 (ℓ i).2 ≤ θ) ∧
        (w225675 (w336998 i).1 ≤ ρ ∧ w225675 (w336998 i).2 ≤ ρ) ∧
        (w225675 (w962033 (w336998 i).1) ≤ δ ∧ w225675 (w962033 (w336998 i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, w225675 x ≤ dist x y + w225675 y := fun x y => dist_triangle x y 0
    have w734129 : 100 * o ≤ w809109 * o := mul_le_mul_of_nonneg_right w916902 ho.le
    by_cases w926297 : 2 * (w809109 + 2) * o ≤ ρ
    · obtain ⟨w336998, I₀, hrec⟩ := w794063 hL ℓ (R := R₁) (B := w912200) (o := o) hR₁ w082940 w855776
        (fun i => ⟨(w775088 i).1.mono (le_max_left _ _) (le_max_left _ _),
          (w775088 i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have w463900 : w809109 * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * w779333) / w930011) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) w082940)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ w462273.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨w336998, I₀, (w809109 + 2) * o, mul_pos (by linarith only [w916902]) ho, by linarith only [w926297, w734129, ho],
        by linarith only [w734129, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, w367731⟩, ⟨w110546, w469865⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : w912200 + w809109 * R₁ * Real.log (2 * R₁ / δ) ≤ w260298 := by rw [w081617]; linarith only [w463900]
      have w181890 : w809109 * R₁ ≤ R' := le_of_eq w670018.symm
      refine ⟨hlv, ⟨hr1.mono w181890 hB1, w367731.mono w181890 hB1⟩,
        ⟨by linarith only [w110546, w235450], by linarith only [w469865, w235450]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (w336998 i).1 (ℓ i).1
        linarith only [this, w110546, (hℓ i).1, w235450, w926297, ho, w734129]
      · have := hn (w336998 i).2 (ℓ i).2
        linarith only [this, w469865, (hℓ i).2, w235450, w926297, ho, w734129]
    · push_neg at w926297
      have h0 : h.IsRat (0 : h.W.M.F) R' w260298 := Ext.IsRat.v665726.mono (by linarith only [hR']) w004316
      have w308160 : w964890 (∅ : Finset v642603) (0 : h.W.M.F) := fun g _ _ _ => h.W.w396783 g
      have w372495 : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [w337119, hρ]
        linarith only [this, w283694]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [w372495],
        by linarith only [w926297, w734129, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = w225675 y := fun y => dist_comm 0 y
      refine ⟨⟨w308160, w308160⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [w986523]; linarith only [hρ]
      · simp only [w986523]; linarith only [hρ]
      · rw [w806347.w541411]; exact w082940.le
      · rw [w806347.w541411]; exact w082940.le
  have w706168 := fun i => (w887369 i).1
  have w098450 := fun i => (w887369 i).2.1
  have w752278 := fun i => (w887369 i).2.2.1
  have hnm := fun i => (w887369 i).2.2.2.1
  have hp0 := fun i => (w887369 i).2.2.2.2
  set φ := (w590413 h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (w590413 h.toExt).spec I₀
  have hφ1 : ∀ i, φ (w336998 i).1 = g • (w336998 i).1 := fun i => hg _ (w706168 i).1
  have hφ2 : ∀ i, φ (w336998 i).2 = g • (w336998 i).2 := fun i => hg _ (w706168 i).2
  have hgn : ∀ x : h.W.M.F, w225675 (g • x) = w225675 x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.w396783 g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, w106374 (φ (w336998 i).1) := fun i => by rw [hφ1]; exact ((w098450 i).1.v481252 g).mean
  have w009678 : ∀ i, w106374 (φ (w336998 i).2) := fun i => by rw [hφ2]; exact ((w098450 i).2.v481252 g).mean
  have hn1 : ∀ i, w225675 (φ (w336998 i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, w225675 (φ (w336998 i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, w636320 (A • φ (w336998 i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((w098450 i).2.v481252 g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (w336998 i).1) ∪
    (Finset.univ.image fun i => A • φ (w336998 i).2) ∪ {0} with w850221
  set w682678 : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (w336998 i).1, A • φ (w336998 i).2)) ∪
      (Finset.univ.image fun i => (φ (w336998 i).1, (0 : h.W.M.F))) with w175436
  have w703501 : ∀ y ∈ Y, (∃ i, y = φ (w336998 i).1) ∨ (∃ i, y = A • φ (w336998 i).2) ∨ y = 0 := by
    intro y hy
    rw [w850221] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have w224487 : ∀ q ∈ w682678, ∃ i, q = (φ (w336998 i).1, A • φ (w336998 i).2) ∨ q = (φ (w336998 i).1, 0) := by
    intro q hq
    rw [w175436] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have w722820 : ∀ i, φ (w336998 i).1 ∈ Y := fun i => by
    rw [w850221]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (w336998 i).1) (Finset.mem_univ i)))
  have w594193 : ∀ i, A • φ (w336998 i).2 ∈ Y := fun i => by
    rw [w850221]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (w336998 i).2) (Finset.mem_univ i)))
  have w597482 : (0 : h.W.M.F) ∈ Y := by
    rw [w850221]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (w336998 i).1, A • φ (w336998 i).2) ∈ w682678 := fun i => by
    rw [w175436]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (w336998 i).1, A • φ (w336998 i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (w336998 i).1, (0 : h.W.M.F)) ∈ w682678 := fun i => by
    rw [w175436]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (w336998 i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have w776505 : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [w850221]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, w417284]
  have hPc : (w682678.card : ℝ) ≤ 4 * G := by
    have h1 : w682678.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [w175436]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (w682678.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, w417284]
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w583792 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul w120795 w499485 (by linarith only [hρ]) w736210.le
  have w752856 : w026761 Y w682678 (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases w703501 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, w499485, w633919, w736210]⟩
      · refine ⟨w907395.w721383 (w009678 i) A, ?_⟩
        rw [w889675]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, w583792, w633919, w736210]
      · exact ⟨w560912.w745794, by rw [w986523]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := w224487 q hq
      · exact ⟨w722820 i, w594193 i, hb2 i⟩
      · exact ⟨w722820 i, w597482, ⟨0, (Ext.IsRat.v665726 (h := h.toExt)).range⟩⟩
  have hadm : w600472 Y r' κ (w094200 h.toExt r') := by
    intro z hz
    obtain ⟨w100591, hzb, w815141, J, w513829, hzJ⟩ := hz
    refine ⟨w100591, hzb, w815141, fun y hy => ?_⟩
    have w333658 : 0 ≤ w225675 z := w603083 z
    have hip : ∀ x : h.W.M.F, w964890 I₀ x → w225675 (w962033 x) ≤ δ → |w530770 (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (w806347.w554178 h.toExt hx w513829 hzJ).trans
        (mul_le_mul hpx w815141 w333658 w082940.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg w082940.le (by linarith only [w043897])) hA'
    rcases w703501 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (w706168 i).1 (hp0 i).1).trans hκ'
    · rw [w126598, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (w706168 i).2 (hp0 i).2) A.coe_nonneg
    · rw [w468558, abs_zero]; exact w336326
  set H₀ : ℝ := 10 ^ 4 * w171972 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with w004413
  set H : ℝ := 10 ^ 4 * w171972 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with w736681
  have w819175 : 0 ≤ 10 ^ 4 * w171972 := mul_nonneg (by norm_num) (by linarith only [w221389])
  have w334555 : 0 ≤ H₀ := mul_nonneg (mul_nonneg w819175 (pow_nonneg w736210.le 6)) (sq_nonneg _)
  have w169026 : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w417284 (by norm_num)) w819175)
      (sq_nonneg _)
  have w152520 : 0 ≤ H := w334555.trans w169026
  have w184933 : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [w004413, w736681]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right w120795 w334555
  have w082879 : R' ≤ G ^ 2 := by
    rw [w670018, pow_two]; exact mul_le_mul w412065 (max_le hR w417284) (by linarith only [hR₁]) w736210.le
  have w235826 : (0 : ℝ) ≤ w912200 := le_max_right B 0
  have w488614 : w912200 ≤ G := max_le hB w736210.le
  have w165211 : ∀ s : v750023 h p, s.v725453 ≤ w779333 → ∀ x : h.W.M.F, h.IsRat x R' w260298 → w225675 (w962033 x) ≤ δ →
      (h.v485645 p).b (φ x) s.v749107 ≤ H₀ := by
    intro s hs x hx hpx
    have w031730 : w225675 (w962033 x) * (1 + w * w779333) ≤ w930011 := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h w809109 m0 hL p s x R' w912200 w779333 w930011 hR' w462273 w904983 hs hx w031730
    rw [max_eq_left w235826] at h1
    exact h1.trans (w806347.w521188 w281082.symm hE w221389 (by linarith only [w916902]) w412065 hR' w082879 w235826 w488614)
  have w424520 : 0 ≤ r' := by linarith only [w043897]
  have hbound : ∀ n ∈ (v640539.w435195 (h.w683382 p)).w003193 (w094200 h.toExt r') v887503.o (2 * K),
      ∀ y ∈ Y, (v640539.w435195 (h.w683382 p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, w721173, -⟩ := v750023.w102126 w424520 (fun z hz => hz) hn
    subst hsn
    have hsL : s.v725453 ≤ w779333 := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at w721173; exact w721173
    have hvol : s.v749107 ∈ w108910 (h.w683382 p) := s.w296547.1
    show (h.w683382 p).v485645.b y s.v749107 ≤ H
    rcases w703501 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (w165211 s hsL _ (w098450 i).1 (hp0 i).1).trans w169026
    · rw [w048446 hvol A (w009678 i)]
      exact (mul_le_mul_of_nonneg_left (w165211 s hsL _ (w098450 i).2 (hp0 i).2) A.coe_nonneg).trans w184933
    · rw [w045717 hvol]; exact w152520
  have w055743 : ∀ y ∈ Y, (v640539.w435195 (h.w683382 p)).b y v887503.o = 0 :=
    fun y _ => w877358.w206923 (v := (h.w683382 p).v485645) y
  obtain ⟨w966046, w768006⟩ := w806347.w632052 (K := K) w616420 w221389 w736681
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow w966046 w768006 (by norm_num)) (by norm_num)).trans hK
  have hK1 := w806347.w336864 w966046 w336326 w429160 hK2
  have w688451 : 1 ≤ G ^ 2 := one_le_pow₀ w417284
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos w736210 3))
  have w316566 : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) w417284
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos w736210 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := w907395.w499228 (v640539.w435195 (h.w683382 p)) v887503.o Y w682678
    (w094200 h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    w518810 w752856 w776505 hPc hadm hbound w055743 (by linarith only [w417284]) (by linarith only [w688451])
    w043897 w152520 hε0 w316566 he0 (w806347.w174030 w616420) w336326 hK1 hK2
  obtain ⟨s, w279360, -, w721173, -⟩ := v750023.w102126 w424520 (fun z hz => hz) hΛ
  have hsL : s.v725453 ≤ w779333 := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at w721173; exact w721173
  have w258792 : ρ + θ ≤ 2 * G := by linarith only [w002545, w499485]
  have w852561 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ w417284 (by norm_num)
  refine ⟨{
      w336998 := w336998, I₀ := I₀, w119464 := w706168, θ := θ, w890118 := w965683, w305471 := w752278, norm_le := hnm,
      s := s, Y := Y, w682678 := w682678, mem := fun i => ⟨w722820 i, w594193 i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, w439389 := w752856, adm := hadm,
      w050415 := by rw [w279360]; exact hst, w963999 := w336326, w174030 := ?_, w162176 := ?_, w318159 := ?_,
      w904357 := hA, w349825 := ?_, one_le := w043897
    }, ?_, ?_⟩
  · refine w740289.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) w417284
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos w736210 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left w258792 (pow_nonneg w736210.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg w736210.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul w120795 w258792 (by linarith only [w965683, hρ]) w736210.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg w736210.le 7
    rw [hr']; linarith only [h1, h2, w852561, h3]
  · exact w806347.w417895 w281082.symm hE w221389 hc (le_max_left _ _) hsL w098709
  · obtain ⟨w747348, w583709, w462446, w810668, w623347, w355749⟩ := w806347.w786346 (c := max c 300) w616420 hA' w120795 hρ w499485 ho w669503 w283694
      w916902 w965683 w002545 w003906 he0.le w336326 w740289 (le_max_right _ _)
    exact ⟨w747348, w583709, w462446, w810668, w623347, w355749⟩

end w920300.w196431
