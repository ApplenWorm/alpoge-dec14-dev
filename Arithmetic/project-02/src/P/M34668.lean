import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w924271
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def w836529 (C : w569116 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : w569116 R g :=
  ⟨C.w658876, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : w569116 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem w368884 (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem w087841 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((w836529 C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [w836529, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, w368884]

theorem w062255 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.w644832 μ (w836529 C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [w569116.c, w087841 hcoeff, add_sub_cancel]

private theorem w833105 (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem w143604 (hC : C.v225906) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (w836529 C μ Φ).v225906 := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (w836529 C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (w836529 C μ Φ).f l := by
        simp only [w836529, smul_smul, w368884, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [w825002]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [w836529, hC.one]
  · simp [w836529, hC.zero j hj]
  · rw [w087841 hcoeff, hC.w730648 j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (w836529 C μ Φ).f i * (w836529 C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [w836529, map_mul, w075639]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem w931805 : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (w836529 C μ Φ).ring := by
  rw [w569116.ring, AlgHom.map_adjoin, w569116.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (w836529 C μ Φ).f l := by
      simp only [w836529, smul_smul, w368884, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact w806388 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact w806388 _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem w706221 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.v307400) :
    (w836529 C μ Φ).v307400 := by
  intro j w hw
  rw [(w062255 hcoeff).2, h j w hw, mul_zero]

theorem w921190 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem w103897 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.v645707) :
    (w836529 C μ Φ).v645707 := by
  refine ⟨?_, fun k hk w105152 => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, w921190 hcoeff, smul_smul, w368884]
    simp
  · change ((w836529 C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [w087841 hcoeff, h.2 k hk w105152, mul_zero]

theorem w918189 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem w223963 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (w836529 C μ Φ).v137121 i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.v137121 i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((w836529 C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, w087841 hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [w368884, w368884]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold w569116.v137121
  rw [finsum_congr key, ← mul_finsum' _ _ (w833105 Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, w368884, ← sub_eq_add_neg]
  ring

theorem w625227 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (w836529 C μ Φ).f h' * LaurentSeries.derivative R ((w836529 C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [w921190 hcoeff, smul_smul, w368884, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [w836529, map_smul, w918189 hcoeff, map_mul]
  simp only [w075639, map_mul]
  ring

theorem w281398 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (w836529 C μ Φ).v511422 = C.v511422 := by
  unfold w569116.v511422
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.w658876} => C.v137121 C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.w658876} => (w836529 C μ Φ).v137121
      (w836529 C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (w836529 C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((w836529 C μ Φ).f ((w836529 C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (w836529 C μ Φ).top = C.top from rfl]
    rw [w625227 hcoeff, w223963 hcoeff, ← mul_assoc, w368884, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.w658876} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [w368884, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem w768716 (hC : C.v225906) (hΦ : w575226 μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : w569116 R g, C'.v225906 ∧ C.w644832 μ C' ∧ C.v463352 C' μ Φ ∧ C'.v511422 = C.v511422 ∧ (C.v645707 → C'.v645707) ∧
      (C.v307400 → C'.v307400) :=
  ⟨w836529 C μ Φ, w143604 hC hcoeff, w062255 hcoeff, ⟨hΦ, w931805⟩, w281398 hcoeff,
    w103897 hcoeff, w706221 hcoeff⟩

end w439130.w705092.w541206.w924271
