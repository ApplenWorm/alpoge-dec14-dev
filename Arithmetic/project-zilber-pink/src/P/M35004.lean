module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace w883580

open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

noncomputable def w600871 (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w => (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open scoped Classical in
noncomputable def w114254 (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w => if w.IsReal then Finset.Icc (-(N : ℤ)) N ×ˢ {0}
    else Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem w751820 {α : K} {r : ℝ} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

theorem w312032 {s a b : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) :
    |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have h5 : |a / s - b / s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h5

theorem w251409 {s : ℝ} (hs : 0 < s) {α β : K}
    (h : w600871 s α = w600871 s β) : house (α - β) ≤ 2 * s := by
  rw [w751820 (by linarith)]
  intro φ
  have hw := congrFun h (InfinitePlace.mk φ)
  simp only [w600871, Prod.mk.injEq] at hw
  have w795422 := w312032 hs hw.1
  have w588651 := w312032 hs hw.2
  have key : ‖φ (α - β)‖ = ‖(InfinitePlace.mk φ).embedding (α - β)‖ := by
    rcases InfinitePlace.embedding_mk_eq φ with h' | h'
    · rw [h']
    · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  rw [key, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem w937752 {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    w600871 s α ∈ w114254 ⌈R / s⌉₊ := by
  classical
  have hR : 0 ≤ R := (house_nonneg α).trans hα
  have hN : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hbound : ∀ t : ℝ, |t| ≤ R →
      ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) (⌈R / s⌉₊ : ℤ) := by
    intro t ht
    rw [abs_le] at ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ hs]
      nlinarith [div_mul_cancel₀ R hs.ne']
    · have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 : t / s ≤ R / s := div_le_div_of_nonneg_right ht.2 hs.le
      exact_mod_cast h1.trans (h2.trans hN)
  simp only [w114254, Fintype.mem_piFinset]
  intro w
  have hb : ‖w.embedding α‖ ≤ R := (w751820 hR).1 hα _
  have w795422 : |(w.embedding α).re| ≤ R := (Complex.abs_re_le_norm _).trans hb
  have w588651 : |(w.embedding α).im| ≤ R := (Complex.abs_im_le_norm _).trans hb
  split_ifs with hw
  · rw [Finset.mem_product]
    refine ⟨hbound _ w795422, ?_⟩
    have h0 : (w.embedding α).im = 0 := by
      rw [← (isReal_iff.1 hw).coe_embedding_apply]
      exact Complex.ofReal_im _
    simp [w600871, h0]
  · rw [Finset.mem_product]
    exact ⟨hbound _ w795422, hbound _ w588651⟩

theorem w844655 (N : ℕ) : (w114254 (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [w114254, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [apply_ite Finset.card, Finset.card_product, hI, Finset.card_singleton, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp only [← not_isReal_iff_isComplex]

end w883580
