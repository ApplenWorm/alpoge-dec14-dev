import P.M79455
import P.M50120
import P.M44677

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem w129929 (a : ℝ≥0) (n : ℤ) : w553964 (a ^ n) = n * w553964 a := by
  unfold w553964
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem w240364 {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : w553964 a ≤ w553964 a' ↔ a' ≤ a := by
  unfold w553964
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem w607921 {a : ℝ≥0} (ha : a ≠ 0) : 0 < w553964 a ↔ a < 1 := by
  unfold w553964
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem w005206 {a : ℝ≥0} (h : w553964 a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [w553964] at h
  exact ⟨ha, (w607921 ha).mp (by rw [h]; exact one_pos)⟩

section w815563

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w815563 F S}

namespace w398337
variable (h : w398337 b M)
include h

theorem w239868 (i : S.ι) : M.red i 0 = 0 :=
  (h.w156057 i 0 (by simp)).mpr (by simp)

theorem w668737 (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.w369072 i 1

theorem w241795 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.w315292 i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.w239868 i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem w286203 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.w315292 i f (-f') hf (by rwa [Valuation.map_neg]), h.w241795 hf', sub_eq_add_neg]

theorem w719955 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem w924352 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem w585049 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem w297342 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.w668737 i
  | succ n ih =>
    rw [pow_succ, h.w574632 i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem w503447 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.w239868 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.w315292 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.w924352 hga ih'.2⟩

theorem w000182 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.w668737 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.w574632 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.w585049 hga ih'.2⟩

theorem w978195 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.w156057 i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem w675989 {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.w574632 i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ w029106, h.w668737 i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem w902229 {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.w574632 i _ _ hf hi.le, h.w675989 hg, div_eq_mul_inv]

theorem w096968 {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.w297342 hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.w675989 hm, h.w297342 hf.le]

theorem w511416 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.w286203 hf hf']
  exact h.w156057 i _ (h.w719955 hf hf')

theorem w098248 (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem w867490 {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.w574632 i _ _ (by rw [h.ext]; exact hc) hf, h.w369072]

theorem w692426 {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.w369072 i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.w511416 h1 h0, ← map_sub, h.ext]
  exact hc

end w398337

end w815563

section w515102
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w267866.v328374 (b : w267866 L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem w267866.v179990 (b : w267866 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.v328374 ha).le

theorem w267866.v004010 (b : w267866 L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : w553964 (b.1 t⁻¹) = 1 := by rw [map_inv₀, w012748, h]; norm_num
    obtain ⟨h1, h2⟩ := w005206             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := w005206 h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem w267866.v703727 (b : w267866 L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem v696127.v263823 (hB : v696127 L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem v696127.v951725 (hB : v696127 L t) : Infinite L := by
  haveI := hB.w861047
  infer_instance

end w515102

namespace w753444
variable {L : Type} [Field L] (S : w753444 L)

theorem w842525 {β : S.w931005} : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  unfold v259673
  rw [Set.Finite.mem_toFinset]
  rfl

theorem w104225 {β : S.w931005} : β ∉ S.v259673 ↔ S.w224517 β = β := by
  rw [S.w842525, not_not]

theorem w372907 : Function.Involutive S.w224517 := S.w460929

theorem w818513 : Function.Injective S.w224517 := S.w372907.injective

theorem w138438 : Function.Bijective S.w224517 := S.w372907.bijective

theorem w093545 {β : S.w931005} : S.w224517 β ∈ S.v259673 ↔ β ∈ S.v259673 := by
  rw [S.w842525, S.w842525, S.w460929, ne_comm]

theorem w883876 (hI : w419132) (i : S.ι) :
    {P : w877358 L (S.K i) | (⟨i, P⟩ : S.w931005) ∉ S.v259673}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : w877358 L (S.K i) | (⟨i, P⟩ : S.w931005) ∈ S.v259673}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.v259673.finite_toSet
  have h2 := (Set.infinite_univ (α := w877358 L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end w753444

namespace w289150
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : w753444 L} (M : w289150 Ω F S)

theorem w827493 (x : w877358 Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem w506214 {x : w877358 Ω F} {β : S.w931005} : M.Over x (S.w224517 β) ↔ M.Over x β := by
  unfold Over
  rw [S.w460929]
  exact Or.comm

theorem w456593 {x : w877358 Ω F} {β γ : S.w931005} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.w224517 β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.w224517 (S.w224517 γ) := (S.w460929 γ).symm
      _ = S.w224517 β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.w818513 (h2.symm.trans h1)

theorem w873980 (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [v129527, Set.mem_setOf_eq, M.w506214, S.w460929]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [w030724 Ω F]

def ring (hC : w325526) (β : S.w931005) : Subring F where
  carrier := M.v129527 β
  zero_mem' := ⟨fun x _ => x.w919951 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.w133803 hC.w041664 (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.w252861 Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.w058150 hC.w633397 (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.w621548 hC.w633397 (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem w016900 (hC : w325526) (β : S.w931005) : (M.ring hC β : Set F) = M.v129527 β := rfl

theorem w696531 (hC : w325526) (β : S.w931005) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.v129527 β := Iff.rfl

theorem w766522 (hC : w325526) {b : Valuation Ω ℝ≥0} (h : w398337 b M.tow815563) (β : S.w931005) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.v129527 β :=
  ⟨fun x _ => x.w133803 hC.w041664 c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem w686996 (hC : w325526) (β : S.w931005) {a : F} (ha : a ∈ M.v129527 β) (n : ℕ) : a ^ n ∈ M.v129527 β :=
  (M.ring hC β).pow_mem ha n

theorem w303253 (hC : w325526) (β : S.w931005) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.v129527 β) : ∑ j ∈ s, g j ∈ M.v129527 β :=
  (M.ring hC β).sum_mem hg

theorem w843749 (hC : w325526) (β : S.w931005) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.v129527 β) : ∏ j ∈ s, g j ∈ M.v129527 β :=
  (M.ring hC β).prod_mem hg

end w289150


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

namespace w877358

theorem w424189 (hC : w325526) {a : F} (ha : P.v494659 0 a) : P.v494659 1 (a - algebraMap k F (P.val a)) :=
  P.w086193 hC.w701526 ha

theorem v511997 (hC : w325526) : P.val (1 : F) = 1 := by
  simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (1 : k)

theorem v286949 (hC : w325526) {a : F} (ha : P.v494659 0 a) : P.val (-a) = -P.val a := by
  apply P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.w621548 hC.w633397 (P.w424189 hC ha)

theorem v701206 (hC : w325526) {a a' : F} (ha : P.v494659 0 a) (ha' : P.v494659 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ha (P.w621548 hC.w633397 ha'),
    P.v286949 hC ha', sub_eq_add_neg]

theorem w433400 (hC : w325526) {a : F} (ha : P.v494659 0 a) (n : ℕ) : P.v494659 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.w133803 hC.w041664 (1 : k)
  | succ n ih => simpa [pow_succ] using P.w058150 hC.w633397 ih ha

theorem v855644 (hC : w325526) {a : F} (ha : P.v494659 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.v511997 hC
  | succ n ih =>
    rw [pow_succ, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w433400 hC ha n) ha, ih,
      pow_succ]

theorem v089108 (hC : w325526) {a : F} (ha : P.v494659 0 a) : P.val a = 0 ↔ P.v494659 1 a := by
  constructor
  · intro h
    simpa [h] using P.w424189 hC ha
  · intro h
    exact P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (by simpa using h)

theorem v385516 (hC : w325526) {a : F} (ha0 : a ≠ 0) (ha : P.v494659 0 a) : P.val a ≠ 0 ↔ P.v121985 a = 0 := by
  rw [Ne, P.v089108 hC ha, P.w428718 ha0]
  have := (P.w428718 ha0).mp ha
  omega

theorem w981085 (hC : w325526) {a : F} (ha0 : a ≠ 0) (ha : P.v121985 a = 0) : P.v494659 0 a⁻¹ :=
  Or.inr (by rw [P.w926864 hC.w633397 ha0, ha]; rfl)

theorem v122144 (hC : w325526) {a : F} (ha0 : a ≠ 0) (ha : P.v121985 a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr ha.ge) (P.w981085 hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.v511997 hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem v834441 (hC : w325526) {a a' : F} (ha : P.v494659 0 a) (ha0 : a' ≠ 0) (ha' : P.v121985 a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ha (P.w981085 hC ha0 ha'),
    P.v122144 hC ha0 ha', div_eq_mul_inv]

theorem v722519 (hC : w325526) {a : F} (ha0 : a ≠ 0) (ha : P.v121985 a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.v855644 hC (Or.inr ha.ge)]
  · have hm : P.v121985 (a ^ m) = 0 := by rw [P.v182947 hC.w633397 ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.v122144 hC (pow_ne_zero m ha0) hm,
      P.v855644 hC (Or.inr ha.ge)]

theorem v210575 (hC : w325526) (c : k) {a : F} (ha : P.v494659 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 c) ha,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]

theorem w762136 (hC : w325526) {a a' : F} (ha : a ≠ 0) (h : P.v121985 a < P.v121985 a') :
    P.v121985 (a + a') = P.v121985 a := by
  have hM := hC.w633397
  have hA := hC.w252861
  have h1 : P.v494659 (P.v121985 a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.v755959 hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra w713276
  have h2 : P.v494659 (P.v121985 a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.v494659 (P.v121985 a + 1) a' := Or.inr (by omega)
  have h4 := P.w305260 hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem w108005 (hC : w325526) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.v121985 a ≠ P.v121985 a') :
    P.v121985 (a + a') = min (P.v121985 a) (P.v121985 a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.w762136 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.w762136 hC ha' h', min_eq_right h'.le]

end w877358

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem w877358.w876567 {P Q : w877358 k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def w205338.symm (φ : w205338 k F F') : w205338 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem w877358.w510869 (φ : w205338 k F F') (P : w877358 k F) : (P.v412612 φ).v412612 φ.symm = P := by
  apply w877358.w876567
  ext a
  simp [w877358.v412612, w205338.symm, ValuationSubring.mem_comap]

theorem w877358.w430563 (φ : w205338 k F F') (Q : w877358 k F') : (Q.v412612 φ.symm).v412612 φ = Q := by
  apply w877358.w876567
  ext a
  simp [w877358.v412612, w205338.symm, ValuationSubring.mem_comap]

theorem w877358.w455234 (φ : w205338 k F F') : Function.Bijective (w877358.v412612 (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨w877358.v412612 φ.symm, w877358.w510869 φ, w877358.w430563 φ⟩

end Transport

namespace w289150
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : w753444 L} (M : w289150 Ω F S)

def w361913 (β : S.w931005) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.v121985 a

theorem w686638 (β : S.w931005) (a : F) (s : Finset (w877358 Ω F))
    (hs : ∀ x, M.Over x β → x.v121985 a ≠ 0 → x ∈ s) :
    M.w361913 β a = ∑ x ∈ s, if M.Over x β then x.v121985 a else 0 := by
  unfold w361913
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.v121985 a) = fun x => if M.Over x β then x.v121985 a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [w030724 Ω F]

theorem w341299 (hC : w325526) (β : S.w931005) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.w361913 β (a * a') = M.w361913 β a + M.w361913 β a' := by
  have hM := hC.w633397
  let s := (hC.w907986 Ω F a ha).toFinset ∪ (hC.w907986 Ω F a' ha').toFinset
  have h1 : ∀ x : w877358 Ω F, M.Over x β → x.v121985 (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : w877358 Ω F, M.Over x β → x.v121985 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : w877358 Ω F, M.Over x β → x.v121985 a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.w686638 β _ s h1, M.w686638 β _ s h2, M.w686638 β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem w512269 (hC : w325526) (β : S.w931005) {a : F} (ha : a ≠ 0) : M.w361913 β a⁻¹ = -M.w361913 β a := by
  let s := (hC.w907986 Ω F a ha).toFinset
  have h1 : ∀ x : w877358 Ω F, M.Over x β → x.v121985 a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.w926864 hC.w633397 ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : w877358 Ω F, M.Over x β → x.v121985 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.w686638 β _ s h1, M.w686638 β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.w926864 hC.w633397 ha
  · rfl

theorem w252282 (hC : w325526) (β : S.w931005) {c : Ω} (hc : c ≠ 0) : M.w361913 β (algebraMap Ω F c) = 0 := by
  rw [M.w686638 β _ ∅ fun x _ hx => absurd (hC.w041664 Ω F x c hc) hx]
  simp

theorem w206559 (hC : w325526) (β : S.w931005) {c : Ω} (hc : c ≠ 0) (a : F) : M.w361913 β (c • a) = M.w361913 β a := by
  unfold w361913
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.w107207 hC.w633397 hC.w041664 hc]

theorem w224342 (hC : w325526) (β : S.w931005) {a : F} (ha : a ≠ 0) (n : ℕ) : M.w361913 β (a ^ n) = n * M.w361913 β a := by
  induction n with
  | zero => simpa using M.w252282 hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.w341299 hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem w731285 (hC : w325526) (β : S.w931005) {a : F} (ha : a ≠ 0) (n : ℤ) : M.w361913 β (a ^ n) = n * M.w361913 β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.w224342 hC β ha]
  · rw [zpow_neg, zpow_natCast, M.w512269 hC β (pow_ne_zero m ha), M.w224342 hC β ha]
    ring

end w289150

namespace w289150
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
variable {S : w753444 L} (M : w289150 Ω F S)

theorem w151807 (hC : w325526) (β : S.w931005) {a : F} (ha : a ≠ 0) :
    M.w361913 β a = ∑ x ∈ (hC.w907986 Ω F a ha).toFinset, if M.Over x β then x.v121985 a else 0 :=
  M.w686638 β a _ fun x _ hx => by simp [hx]

theorem w816720 {β : S.w931005} {a : F} (hp : ∀ x, M.Over x β → x.v494659 0 a) (ha : a ≠ 0) (x : w877358 Ω F) :
    0 ≤ if M.Over x β then x.v121985 a else 0 := by
  split_ifs with h
  · exact (x.w428718 ha).mp (hp x h)
  · exact le_rfl

theorem w943250 (hC : w325526) {β : S.w931005} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.v494659 0 a) :
    0 ≤ M.w361913 β a := by
  rw [M.w151807 hC β ha]
  exact Finset.sum_nonneg fun x _ => M.w816720 hp ha x

theorem w571649 (hC : w325526) {β : S.w931005} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.v494659 0 a)
    {x : w877358 Ω F} (hx : M.Over x β) : x.v121985 a ≤ M.w361913 β a := by
  by_cases h0 : x.v121985 a = 0
  · rw [h0]
    exact M.w943250 hC ha hp
  rw [M.w151807 hC β ha]
  have hmem : x ∈ (hC.w907986 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.w816720 hp ha y) hmem
  simpa [hx] using this

theorem w858756 (hC : w325526) {β : S.w931005} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.v494659 0 a) :
    M.w361913 β a = 0 ↔ ∀ x, M.Over x β → x.v121985 a = 0 := by
  rw [M.w151807 hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.w816720 hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end w289150

end w439130.w902588
