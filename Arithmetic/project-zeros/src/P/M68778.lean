module
public import P.M56699
public import P.M34577

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w510689
open w903466 w904492
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem w567365 [DecidableEq (OnePoint K)] {M : w322504.{0} K} (w : OnePoint K → w559729 M) (e : ℕ) :
    w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • w926984 p (N.image (v485831 p e)) (fun v => w ((w143928.v254319 K p).up e v)) (v485831 p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := w385714 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem w409580 {M : w322504.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • w381057 R (Q • x.v311397 A)) ≤ dist x (x.v311397 A) + (Q⁻¹ : ℝ≥0) * √M.v296260 := by
  have hz : (Q • x.v311397 A).v804745 ((R : ℝ≥0) : ℝ) :=
    ((w560912.w750666 x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.v311397 A) (w381057 R (Q • x.v311397 A)) ≤ √M.v296260 := by
    simpa [w381057, hz.w630759, w322504.w948958] using w560912.w756577 (θ := 0) one_pos (Q • x.v311397 A)
  have hd : dist (x.v311397 A) (Q⁻¹ • w381057 R (Q • x.v311397 A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.v311397 A) (w381057 R (Q • x.v311397 A)) := by
    rw [← w903466.v039638, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.v311397 A) + dist (x.v311397 A) (Q⁻¹ • w381057 R (Q • x.v311397 A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem w093234 {M : w322504.{0} K} {x : M.F} {R : ℕ} (h : w327685 x R) : x.v804745 (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {M' : w322504.{0} K} {U : w322504.v821677 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → w559729 M'} {R : ℕ}

theorem w695497 (hw : ∀ v ∈ N, ∀ i, w327685 (w v i) R) (hy : ∀ v ∈ N, w317132 U (w v) (y v)) :
    w317132 U (fun i => w926984 p N (fun v => w v i) s) (w926984 p N y s) := by
  have hyR : ∀ v ∈ N, w327685 (y v) R := fun v w573381 => (hy v w573381).w155751 (hw v w573381)
  have e1 : ∀ i, w926984 p N (fun v => w v i) s = w674138 N (fun v => w v i) R s :=
    fun i => w248261 p N _ s fun v w573381 => hw v w573381 i
  refine w079373 fun a => ?_
  simp only [e1, w248261 p N y s hyR]
  refine w475791 (D := fun i => w272594 N (fun v => w v i) R) (D' := w272594 N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (w420380 s) a
  have w573381 := (N.equivFin.symm v).2
  have e2 : ∀ i, w381057 R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ w573381 i).w381057
  show (U.v500975 fun i => (w381057 R (w (N.equivFin.symm v).1 i)).step b) = (w381057 R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ w573381).w381057]
  exact (hy _ w573381).w794308 (hw _ w573381) b

theorem w814782 (hw : ∀ v ∈ N, ∀ i, w327685 (w v i) R) (hy : ∀ v ∈ N, w317132 U (w v) (y v)) (e : ℕ) :
    w317132 U (fun i => w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [w567365]
  refine w317132.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine w695497 p _ _ (w := fun v => w ((w143928.v254319 K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [w143928.w463702] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [w143928.w463702] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem w435568 {C : ℝ} (hC : ∀ i, (M i).v296260 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, w307669 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, w327685 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := w815501 N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => w381057 _ (((p : ℝ≥0) ^ e) • (x v i).v311397 A),
    fun v i => w179018 _ _, ?_⟩
  filter_upwards [hA] with i hi v w573381
  refine (w409580 _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v w573381, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end w357961.w080701.w510689
