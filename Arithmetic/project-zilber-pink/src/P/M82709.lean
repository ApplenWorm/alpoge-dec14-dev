import P.M05127
import P.M16112
import P.M58712
import P.M68233

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w873567
open MvPolynomial
theorem w467839 (e : ℕ) : w399838.v683949.C.w951767 e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ w387121 hY
  obtain ⟨-, -, -, w197245, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (w197245 i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (w197245 i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = w159011 x φ P ∧
      (∀ b, w073101 (P b) (κ b) (κ a + d)) ∧ ∀ b, w091178 v005914 (P b) :=
    fun i a => w320520 x φ κ v005914 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ w261472 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M w646646 hM using fun i a b => w378320 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have w262360 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => w646646 i a b
  have hL : ∀ τ i a, ∑ b, w960018 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => w646646 i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => w646646 i' a' b) (Finset.mem_univ i)))
  have w835882 : w073101 𝔇 0 (d + 1) := w404691 𝔇 (d + 1) hh
  have w985211 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, w960018 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold w960018
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (w387121 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have w539986 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := w594567 𝔇 (d + 1) w835882
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have w430589 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (w387121 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => w430589 z hz
  let w305071 : Subring ℂ := K.toSubalgebra.toSubring
  have w898641 : w091178 w305071 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem w305071
  have w552198 : ∀ i a b, w091178 w305071 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem w305071
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have w215382 : w159011 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold w159011
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, w073101 (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact w769519 _ _
  have w753407 : ∀ b, w091178 w305071 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem w305071
      · exact zero_mem w305071
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem w305071
  have w226332 := w335090 x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [w215382] at w226332
  have w844297 := w789270 𝔇 Q κ d w835882 w261472 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← w226332]
    exact w636517 x φ κ w305071 K (fun c hc => hc) _ _ w844297 (w741209 w305071 𝔇 Q w898641 w552198 P₀ w753407 l)
  · intro τ χ hχ
    have hr0 : w259806 τ P₀ ≤ 1 := by
      unfold w259806
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, w182434])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (w130160 τ μ 1).trans (by simp)
    have w571671 := w719293 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L w835882 w261472 (hA τ) (hL τ) w262360 k P₀ h0 l
    have hb := w348733 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ w844297
    have w814361 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg w985211 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < v761038 l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have w618006 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (v761038 l : ℕ) := by
      have := w774512 l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := w540047 e d Y _ hY w985211 w539986
    have w795422 := w719796 l.length k (v761038 l) e _ L (Y ^ (2 * e + 5)) hF w618006 w814361 w262360 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (v761038 l : ℂ))‖ = 1 / (v761038 l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold v847465
    rw [Algebra.smul_def, map_mul, hχ, ← w226332, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (v761038 l : ℝ) * ‖χ (w159011 x φ (w392151 𝔇 Q P₀ l))‖
        ≤ 1 / (v761038 l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w571671.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / v761038 l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w795422 (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end w581521.w873567
namespace w581521.w873567.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem w054771 (fin : w383877) (w995679 : w086326) {e c : ℕ} (w754461 : w399838.v683949.C.w951767 e c) : w399838.v683949.C.w248484 e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, w995679⟩ := And.intro (fin e) (w995679 e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, w207706⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => w259253 h (f2 a).1 (w761155 w563635 (f2 a).2)
  have w702372 := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have w024994 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, w456038, w475049⟩ := w754461 R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => w207706 _ _ ((h.w107538 i).1 _ _ (f2 a).1)
      (f1 i _ (w761155 w563635 (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, w570428⟩ := w995679 R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, w456038, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (w207706 k r a i), fun g hg => ⟨⟨w240168 h (fun a => (f2 a).1) hg, fun l =>
      ⟨w570428 k g hg l, fun τ χ t => ?_⟩⟩, fun l => (w475049 k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have w223984 : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have w501625 : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans w223984), sq_nonneg Y]
  rw [show v847465 x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * v847465 x δ 𝔇 1 l g by
    rw [v847465, v847465, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((w475049 k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left w501625 l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left w501625 k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end w581521.w873567.A
namespace w581521.w873567.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem w363070 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (cn : w964983.w731612) (w130284 : v783488.w832119) (w264027 : w343185) (w162415 : w290664 S) {n : ℕ} (_ : n ≤ w608293) :
    ∃ c ≤ w399838.A 9 w608293, w399838.v683949.C.w782795 S n c := by
  obtain ⟨c, w910061, hc⟩ := w399838.w693945.w818637 (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, w910061.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun D Γ M w Ξ Y s 𝔇 β h x _ w807418 ch dl _ => ?_⟩
  obtain ⟨lv, w234606⟩ := ch.w499190
  have w166225 := lv.2.2.1.trans lv.2.2.2
  have w057762 : ∀ Γ, w209888.w816164 D Γ M → ∃ δ, w283858 (w541248 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := w162415 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.w325679, l, w234606⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, w224354⟩, _, w080042⟩ := And.intro (w057762 _ ⟨lv.1, lv.2.1, le_rfl, w166225⟩) (w057762 _ ⟨lv.1, lv.2.1, w166225, le_rfl⟩)
  have ext : ∀ {a b : w682062 D M w}, (∀ y t, w133477 y t a = w133477 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨w579066, w247127, -⟩ := v115716 ch
  obtain ⟨_, Δ, z, w528165, em, -⟩ := ch.emb
  have w293545 : ∀ N, 0 < N → D.w499190 N ≤ D.w499190 3 → ∀ k n (f : Fin n → w682062 D M w), (∀ i, f i ∈ w541248 M w (D.w499190 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.v426578 D := fun N w314287 l k n f m i =>
    em.dim N _ n (fun i => v688623 (f i)) w314287 (fun i => (((w264027 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom w264027 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [w735686 y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, f670928⟩ := v874003 (w := w) cn w130284 w264027 ⟨lv.1, lv.2.1, w166225, le_rfl⟩
  have en := (w221502 D).trans w807418
  have y2 := w234606.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.v426578 D * (W.v426578 D + 2) ^ (W.v426578 D + 1), le_trans ?_ (hc Y y2), fun f _ => w695023 w224354 w579066 ?_
    (w293545 M lv.1 w166225) f fun _ => (w264027 D M w).2.2.1.ge trivial, (⨆ k, w541248 M w (D.w499190 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 w080042.w779923.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (w080042.w779923.2.1 i),
    w695023 w080042 w579066 le_rfl (w293545 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg w247127 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.v426578 D * (W.v426578 D + 2) ^ (W.v426578 D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (w080042.w779923.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ w541248 M w (D.w499190 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, w209888.w771673.w618240 lv.2.2.1 a, b⟩) m
  choose v w573381 using (f670928 k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (w573381 i₀ y t).trans (e₀ k r m y t)⟩,
    w053241 _ v fun j => ?_⟩
  obtain ⟨u, u1, w780697⟩ := (f670928 _ _ (w334639 w224354 m j)).1
  exact (ext fun y t => by simp only [w780697, map_sum, map_pow, w573381] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end w581521.w873567.A
