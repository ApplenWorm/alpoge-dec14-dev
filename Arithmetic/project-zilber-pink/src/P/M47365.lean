module
public import P.M42796
public import P.M34549
public import P.M27479
public import P.M14061

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w508591 (P : Nat.Primes) : w.v040221 P 0 = 0 :=
  w.w156057 P

theorem w933880 {x : w.W.M.F} {R B e : ℝ} (h : w.v090508 x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.v090508 (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (w553956.w488754 _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, w553956.mono (w553956.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [w357961.w903466.v039638]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem w069898 {ι : Type} (ω : v052466) (hω : w.w231743 ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (w386953 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.w809109 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.w152852 (z i) ∧ w510657 (z i) δ R₁ ∧ w.v319926 (z i) ≤ B₀ ∧ |(z i).v463997| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.w152852 ((l.map z).foldr (· ⊞₂ ·) 0) ∧ w510657 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.v319926 ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).v463997| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.w953472 (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.v040221 P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨w553956.w545799 _, w925144 hδ, le_of_eq (w553956.w973360 _), by simp [w345230],
      (dist_self _).le, ω.w064037 fun P _ => by simp [w.w508591]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨w001209, w646542, w094225, w524136, w833574⟩ := hz i List.mem_cons_self
    obtain ⟨w387513, w117776, w957154, w631149, w492105, w567944⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have w816590 : R₁ ≤ S := by nlinarith
    have w302204 : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 < S := hδ.trans_le w386953
    have hB₀ : 0 ≤ B₀ := (w553956.w488754 _ w001209).trans w094225
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.w284840
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, w418967⟩ :=
      w.w567268 hδ w386953 w001209 w387513 (w093547 w646542 w816590) (w093547 w117776 w302204)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨w553956.w939227 _ w001209 w387513, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact w510657.box hδ w646542 w117776
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [w560912.w115079]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add w524136 w631149)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (w357961.w903466.w933315 _ _ _ _).trans (add_le_add w833574 w492105)
    · have hB : ∀ T : Finset (v921748 L),
          ∑ q ∈ T, w.w046855 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.w866283 q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.w046855 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (w418967 q))
      have hM := w.w597227 hω (fun q => w.w046855 q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine v052466.w953472.mono ω (v052466.w953472.v873474 ω w567944 hM) (le_of_eq (by ring)) fun P w572634 hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.w467740 := hω (Finset.mem_coe.mpr w572634)
      have h2' := h2 hSp
      have hsq : dist (w.v040221 P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.v040221 P (z i) ⊞₂ w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.w374367 hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((w418967 _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have w800729 : dist (w.v040221 P (z i) ⊞₂ w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.v040221 P (z i) ⊞₂ (l.map fun j => w.v040221 P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (w357961.w903466.w933315 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.v040221 P (z i) ⊞₂ w.v040221 P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq w800729
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end w178017

end w883580.Field.v690086
