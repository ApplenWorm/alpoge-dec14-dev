module
public import P.M33057
public import P.M51302
import P.M26905
import P.M27479

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w185848 : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem w181275 {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) : w.v040221 P y = w.w420401 (w.w526876 P hP) y := by
  unfold w178017.v040221
  rw [dif_pos hP]
  rfl

private theorem w289258 {ω : v052466} (hω : w.w231743 ω) (f : v921748 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (v921748 L), ∑ q ∈ T, f q * w.w866283 q ≤ B) :
    ω.w953472 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.w467740, f (w.w526876 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then f (w.w526876 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := w185848 w
  have hT := hB (ω.S.attach.image fun P => w.w526876 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : v921748 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.w526876 P.1 (hω P.2)) * w.w866283 (w.w526876 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), w883580.Field.Ext.w866283, w178017.w526876]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine v052466.w953472.mono ω (v052466.w965994 ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem w063073 {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.w152852 (y ⊞₂ z) ∧
      w032032 (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.v319926 (y ⊞₂ z) ≤ B + B' + w.w809109 * S * (2 * S / δ) ∧
      ∀ (ω : v052466), w.w231743 ω → ∀ (K : ℝ), 0 < K →
        ω.w953472 ((Fintype.card w.D : ℝ) * (B + B' + w.w809109 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.v040221 P (y ⊞₂ z)) (w.v040221 P y ⊞₂ w.v040221 P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.v040221 P y) (w.v040221 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, w441784⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, w029106, w596599, w418967⟩ :=
    w883580.Field.v166225.w334004 w.tov166225 w.w949725.box hy₀ hz₀ hδ hS hS'
  have w221876 : 0 ≤ R := w357961.w080701.w032032.v479103 hy₀.range (w883580.Field.w553956.w136977 w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.w809109 * S := mul_nonneg (by linarith [w.w949725.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have w463900 : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.w809109 * S * Real.log (2 * S / δ) ≤ B + B' + w.w809109 * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left w463900 hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine v052466.w953472.mono ω (w289258 w hω f w029106 hK fun T => (w596599 T).trans hH) le_rfl ?_
  intro P w572634 hP
  have hSp : P ∈ w.w467740 := hω w572634
  have hSK : 8 * S * f (w.w526876 P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, w367731⟩ := w418967 (w.w526876 P hSp)
  simp only [w181275 w hSp]
  exact ⟨hr1.trans hSK, w367731.trans (add_le_add le_rfl hSK)⟩

theorem w412318 (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.v040221 P x) (w.v040221 P x') ≤ dist x x' := by
  unfold w178017.v040221
  split_ifs with hP
  · exact w883580.Field.v166225.w586893 w.tov166225 _ x x'
  · simp

theorem w761885 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : v052466) (hω : w.w231743 ω) (h : ω.w953472 ε fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.w809109 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have w221876 : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact w357961.w080701.w032032.v479103 hy₀.range (w883580.Field.w553956.w136977 w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, w264725⟩ := w.w063073 hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := v052466.w953472.exists ω (v052466.w953472.v873474 ω h (w264725 ω hω K hK)) hε
  have hr1 := w.w412318 P y x
  have w367731 := w.w412318 P x' z
  have w532387 : dist (w.v040221 P y) (w.v040221 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.v040221 P y) (w.v040221 P x) (w.v040221 P x') (w.v040221 P z)
    rw [dist_comm x' z] at w367731
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w344415 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.v040221 P y) (w.v040221 P z) := dist_nonneg
  have w579870 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.v040221 P y) (w.v040221 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem v090508.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.v090508 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.v090508 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem v090508.w586441 {x x' : w.W.M.F} {R B e r : ℝ} (h : w.v090508 x R B e) (hx : dist x x' ≤ r) :
    w.v090508 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end w178017

end w883580.Field.v690086
