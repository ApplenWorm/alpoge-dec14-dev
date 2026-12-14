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
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := w385714 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem w409580 {M : w322504.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • w381057 R (Q • x.v311397 A)) ≤ dist x (x.v311397 A) + (Q⁻¹ : ℝ≥0) * √M.v296260 := by
  refine (dist_triangle _ (x.v311397 A) _).trans (add_le_add le_rfl ?_)
  have w694196 : (Q • x.v311397 A).v804745 (R : ℝ≥0) := ((w560912.w750666 x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.v311397 A = Q⁻¹ • Q • x.v311397 A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [w381057, w694196.w630759]
  nth_rw 1 [e]
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left ((w560912.w756577 one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem w093234 {M : w322504.{0} K} {x : M.F} {R : ℕ} (h : w327685 x R) : x.v804745 (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {M' : w322504.{0} K} {U : w322504.v821677 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → w559729 M'} {R : ℕ}

theorem w695497 (hw : ∀ v ∈ N, ∀ i, w327685 (w v i) R) (hy : ∀ v ∈ N, w317132 U (w v) (y v)) :
    w317132 U (fun i => w926984 p N (fun v => w v i) s) (w926984 p N y s) := by
  have int : ∀ v ∈ N, w327685 (y v) R := fun v w573381 => (hy v w573381).w155751 (hw v w573381)
  rw [w248261 p N y s int, funext fun i => w248261 p N (fun v => w v i) s fun v w573381 => hw v w573381 i]
  refine w079373 (w475791 (D := fun i => w272594 N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (w420380 s))
  have w573381 := (N.equivFin.symm v).2
  simp only [w272594, fun i => (hw _ w573381 i).w381057, (int _ w573381).w381057]
  exact (hy _ w573381).w794308 (hw _ w573381) a

theorem w814782 (hw : ∀ v ∈ N, ∀ i, w327685 (w v i) R) (hy : ∀ v ∈ N, w317132 U (w v) (y v)) (e : ℕ) :
    w317132 U (fun i => w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (w926984 p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (v485831 p e), (w143928.v254319 K p).up e v ∈ N := fun v w573381 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 w573381
    rwa [w143928.w463702]
  simp only [w567365]
  exact (w695497 p _ _ (fun v w573381 => hw _ (mem v w573381)) fun v w573381 => hy _ (mem v w573381)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem w435568 {C : ℝ} (hC : ∀ i, (M i).v296260 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, w307669 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, w327685 (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := w815501 N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => w381057 _ ((p : ℝ≥0) ^ e • (x v i).v311397 A),
    fun v i => w179018 _ _, hA.mono fun i hi v w573381 => (w409580 _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).v296260 ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v w573381]

end w357961.w080701.w510689
