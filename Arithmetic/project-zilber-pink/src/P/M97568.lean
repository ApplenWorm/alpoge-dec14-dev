import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

namespace w562111

theorem w160288 {A B : Type} (below : A → B) (w423081 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := w423081 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem w257740 {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (w630835 : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (w630835 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (w630835 (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have w159613 : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (w159613 a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (w159613 a).ne', Real.log_exp]

theorem w913327 {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (w333658 : ∀ a, z a ≠ 0) (w922698 : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have w159613 : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (w333658 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (w922698 a).symm))
  have w728137 : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => w159613 a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (w159613 a).ne', ← Real.log_mul hc w728137.ne']
  exact Real.log_le_log hy h

theorem w379013 (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have w462571 : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) w462571, Real.log_pow]
  push_cast
  ring

end w562111

theorem w439308 : w562111 := by
  intro w874694 w960237 w377618 w674138 w098618 w147444 w377788 w663608 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 w745081 w833760 hsym
  have hyp : w757128 k d s e x₀ v x V := ⟨hd, hx0, hx1, w745081, w833760, hsym⟩
  have w691869 : ∀ b, ∃ γ, w650034 (w913974 k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := w833760 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have w361782 : s ≤ d := by simpa using w745081.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := w874694 k F d s x₀ v hd w745081 w691869
  have w624850 : ∀ C : Matrix (Fin s) (Fin s) k,
      w804520 x₀ ψ (C * v) = algebraMap k L C.det * w804520 x₀ ψ v := hC
  obtain ⟨S, w630835, hS, hsum, w243670⟩ := w377618 k F d x₀ hd hx0 hx1
  have w908846 : w661985 k d x₀ w630835 := w243670
  choose below m w367314 w423081 using fun a : Fin s => (w960237 F L (ψ a).toRingHom).1
  have w657564 : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := w367314
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (w630835 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => w562111.w160288 (below a)
      (fun w => (w423081 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨w873088, h0⟩, h1⟩ := h
    rw [hS _ w873088, h0, h1, min_self, Real.log_one]
    simp
  refine w147444 k L (Fin s) ι x V (w804520 x₀ ψ v) β β' _ hM hfin (fun C w213727 => ?_) ?_
  · have w713276 : algebraMap k L C.det * w804520 x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 w213727) hM
    refine ⟨fun w W hW w119982 => ?_, fun W w119982 => ?_⟩
    · have h := w674138 k F L ι d s e x₀ v x V ψ w630835 W w (fun a => below a W) (fun a => m a W) C hyp w908846 hW
        (fun a z => (w657564 a W).2 z) w119982
      rw [w624850] at h
      rw [hβ]
      exact neg_le_neg (w562111.w257740 x₀ hx0 hx1 w630835 _ _ (FinitePlace.pos_iff.2 w713276) h)
    · have h := w098618 k F L ι d s e x₀ v x V ψ W C hyp w119982
      rw [w624850] at h
      have h' := w562111.w913327 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 w713276) h
      rw [hβ']
      linarith
  · have w446516 := w377788 k F L s x₀ ψ w630835 S _ below m hx0 hx1 hS hsum w657564 w423081
    have w596599 : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (w630835 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have w098827 : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, w098827]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (w647290 x₀ + w836812 F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        w647290 x₀ + w836812 F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := w663608 d s w361782
    have key : (s * w481695 x₀ - w006416 d : ℝ) ≤
        -(s * (w647290 x₀ + w836812 F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [w562111.w379013, w481695]
      nlinarith
    rw [hB] at w446516
    rw [w596599, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end w439130.v274497
