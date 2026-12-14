import Mathlib
import P.M91102
import P.M59705
import P.M94408
import P.M52144
import P.M96322
import P.M72305
import P.M72940
import P.M52327
import P.M69380
import P.M61209
import P.M55562
import P.M37046
import P.M44193

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w524299

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem w918722 {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (w733392.w651222 l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (w733392.V.w966916 l C i) ≤ Height.logHeight (w733392.V.w966916 l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![w733392.V.w966916 l C i, 1] = w733392.V.w966916 l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem w597660 {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem w764529 {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897)
    (C : AddSubgroup (w733392.w651222 l).toAffine.Point) :
    (w733392.g l C).coeff 1 = l - 5 * w733392.v379739 l C ∧
      (w733392.g l C).coeff 0 = -4 * w733392.v150566 l * w733392.v379739 l C - 7 * w733392.v405800 l C := by
  constructor <;> simp [w733392.g, coeff_X, coeff_C, coeff_X_pow]

theorem w363432 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (w733392.w651222 l).map φ = w733392.w651222 (φ l) := by
  ext <;> simp [w733392.w651222, w733392.v150566]

theorem v537254 (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (w702372 : F)
    (w308160 : algebraMap F ℂ w702372 ≠ 0) (w239942 : algebraMap F ℂ w702372 ≠ 1) (L : PeriodPair)
    (hc : w733392.w556726.w069397 L (w733392.v150566 (algebraMap F ℂ w702372)) = w733392.f (algebraMap F ℂ w702372))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (w226332 : (N : ℂ) * w ∈ L.lattice)
    (w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : w099071.G.w498123 L L' w)
    (w744651 : (w733392.w651222 w702372).toAffine.Point)
    (w404670 : ∀ m : (w733392.w651222 w702372).toAffine.Point →+ (w733392.w651222 (algebraMap F ℂ w702372)).toAffine.Point,
      (∀ (x y : F) (h : (w733392.w651222 w702372).toAffine.Nonsingular x y),
        ∃ h' : (w733392.w651222 (algebraMap F ℂ w702372)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m w744651 = w099071.G.w474454 L (algebraMap F ℂ w702372) w) :
    w733392.v818239 (w099071.P.w289135 L') ≤ w733392.v818239 (1728 : ℂ) + Real.log 2 +
      8 * (5 * w733392.v818239 (algebraMap F ℂ w702372) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with w517149
  obtain ⟨m, w942979, w663492⟩ := w733392.C.w082847 F ℂ ι w702372
  have w459353 := w404670 m w663492
  have hao : addOrderOf (w099071.G.w474454 L (ι w702372) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(w099071.G.w046542.w378376 (ι w702372) L hc w N).1 w226332, fun k hk w532320 h => ?_⟩
    exact absurd (w159613 k w532320 ((w099071.G.w046542.w378376 (ι w702372) L hc w k).2 h)) (not_le.2 hk)
  have w449629 : addOrderOf w744651 = N := by
    rw [← addOrderOf_injective m w942979, w459353, hao]
  have w494229 : IsOfFinAddOrder w744651 := addOrderOf_pos_iff.1 (w449629 ▸ hN)
  have : Finite (AddSubgroup.zmultiples w744651) := w494229.finite_zmultiples
  have w472461 : w733392.v121985 w702372 (AddSubgroup.zmultiples w744651) = N := by
    unfold w733392.v121985
    rw [Nat.card_zmultiples, w449629]
  have w573381 := (w733392.F.w984203 F ℂ ι w702372 m w663492 (AddSubgroup.zmultiples w744651)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, w459353] at w573381
  have w734074 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := w733392.w556726.w648934 (ι w702372) L L' hc w734074
  rw [w099071.G.w046542.w374214 (ι w702372) L L' hc w hL'] at h1
  have w117693 : w733392.w556726.w069397 L' (w733392.v150566 (ι w702372)) = (w733392.g w702372 (AddSubgroup.zmultiples w744651)).map ι := by
    rw [h1]
    convert w573381 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) w117693
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) w117693
  simp only [coeff_map, (w099071.G.w046542.w093421 L' _).1, (w099071.G.w046542.w093421 L' _).2] at c1 c0
  have ha : w733392.v150566 (ι w702372) = ι (w733392.v150566 w702372) := by simp [w733392.v150566]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples w744651 with w819175
  obtain ⟨e1, e0⟩ := w764529 w702372 C0
  rw [e1] at c1
  rw [e0] at c0
  set A := w733392.v150566 w702372
  set t1 := w733392.v379739 w702372 C0
  set t2 := w733392.v405800 w702372 C0
  set G2 : F := 4 * (A ^ 2 / 3 - (w702372 - 5 * t1)) with w688451
  set w792351 : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (w702372 - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with w626430
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [w688451, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι w792351 := by
    simp only [w626430, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have w484146 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := w733392.Q w702372 C0 with hq
  set r := w733392.R w702372 C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, w733392.Q, w472461, w688451]
    field_simp
    ring
  have hr' : w792351 = -8 * (N : F) ^ 3 * r := by
    rw [hr, w733392.R, w472461, w626430]
    field_simp
    ring
  have w123259 : w099071.P.w289135 L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * w792351 ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ w484146)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold w099071.P.w289135
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * w792351 ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι w792351 ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have w456530 : w702372 ≠ 0 := fun h => w308160 (by rw [h, map_zero])
  have w199776 : w702372 ≠ 1 := fun h => w239942 (by rw [h, map_one])
  have hV := w733392.V.w742573 F w702372 w456530 w199776 C0
  rw [w472461] at hV
  have hq4 := w918722 w702372 C0 4
  have w578864 := w918722 w702372 C0 5
  have w379607 : Height.logHeight₁ q ≤ Height.logHeight (w733392.V.w966916 w702372 C0) := hq4
  have w617936 : Height.logHeight₁ r ≤ Height.logHeight (w733392.V.w966916 w702372 C0) := w578864
  have hz := w597660 q r
  have hd := w211692.w849443.w762799.w570976 F
  have w827268 : w733392.v818239 (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * w733392.v818239 (ι w702372) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [w211692.w849443.w762799.w975590 F, w733392.G.w223337 F ℂ ι w702372]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [w123259]
  have hm := w211692.w849443.w197112 _ _ h1728 halg
  linarith

theorem w359267 (l : ℂ) (hl : IsAlgebraic ℚ l) (w308160 : l ≠ 0) (w239942 : l ≠ 1) (L : PeriodPair)
    (hc : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (w226332 : (N : ℂ) * w ∈ L.lattice)
    (w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : w099071.G.w498123 L L' w) :
    w733392.v818239 (w099071.P.w289135 L') ≤ w733392.v818239 (1728 : ℂ) + Real.log 2 +
      8 * (5 * w733392.v818239 l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := w099071.G.w046542.w958474 l L hc w N hN w226332
  obtain ⟨S, hS, w285604, w660735⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (w733392.w651222 l).toAffine.Nonsingular x y),
        w099071.G.w474454 L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : w099071.G.w474454 L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have w472461 : addOrderOf (Point.some x y h : (w733392.w651222 l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := w733392.w556726.w755078 l hl x y h w472461
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := w211692.w849443.w762799.w337785 S hS
  obtain ⟨w702372, rfl⟩ : ∃ w702372 : F, algebraMap F ℂ w702372 = l := ⟨⟨l, hm l w285604⟩, rfl⟩
  have w404670 : ∃ w744651 : (w733392.w651222 w702372).toAffine.Point,
      ∀ m : (w733392.w651222 w702372).toAffine.Point →+ (w733392.w651222 (algebraMap F ℂ w702372)).toAffine.Point,
        (∀ (x y : F) (h : (w733392.w651222 w702372).toAffine.Nonsingular x y),
          ∃ h' : (w733392.w651222 (algebraMap F ℂ w702372)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m w744651 = w099071.G.w474454 L (algebraMap F ℂ w702372) w := by
    cases hT : w099071.G.w474454 L (algebraMap F ℂ w702372) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := w660735 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨w253539, rfl⟩ : ∃ w253539 : F, algebraMap F ℂ w253539 = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (w733392.w651222 w702372).toAffine.Nonsingular x0 w253539 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (w733392.w651222 w702372).toAffine
          (algebraMap F ℂ).injective x0 w253539).1 ?_
        convert h using 2
        exact w363432 (algebraMap F ℂ) w702372
      refine ⟨.some x0 w253539 h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 w253539 h0
      rw [e]
  obtain ⟨w744651, w404670⟩ := w404670
  exact v537254 F w702372 w308160 w239942 L hc w N hN w226332 w159613 L' hL' w744651 w404670

def w562696 : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def w832551 : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem w660602 : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → w733392.v818239 l ≤ 7 * w733392.v818239 x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + w733392.v818239 ((w562696.coeff i : ℤ) : ℂ) +
    w733392.v818239 (-((w832551.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := w562696.map (Int.castRingHom ℂ) - C x * w832551.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((w562696.coeff i : ℤ) : ℂ) + x * (-((w832551.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have w908940 : ∀ i, IsAlgebraic ℚ ((w562696.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((w832551.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have w672395 : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (w908940 i).add (hx.mul (hBi i))
  have w215382 : f.eval 0 = 256 := by
    simp [hf, w562696, w832551]
  have w029106 : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at w215382
    norm_num at w215382
  have w092787 : f.eval l = 0 := by
    simp only [hf, w562696, w832551, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : w562696.natDegree ≤ 6 := by
    unfold w562696
    compute_degree
  have hB : w832551.natDegree ≤ 6 := by
    unfold w832551
    compute_degree
    norm_num
  have w795580 : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have w432456 := w211692.w849443.w762799.w812595 f w029106 w672395 l w092787
  have w220495 : ∀ i, w733392.v818239 (f.coeff i) ≤ w733392.v818239 x + (Real.log 2 +
      w733392.v818239 ((w562696.coeff i : ℤ) : ℂ) + w733392.v818239 (-((w832551.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := w211692.w849443.w076267 _ _ (w908940 i) (hx.mul (hBi i))
    have h2 := w211692.w849443.w197112 _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), w733392.v818239 (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, w733392.v818239 (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => w211692.w849443.w762799.w663510 _ (w672395 i))
  have w182475 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => w220495 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at w182475
  have w463900 : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast w795580)
  push_cast at w182475
  linarith

end

end w211692.w849443.w524299

namespace w211692.w849443

theorem w429102 : w211692.w849443.v342601 := by
  obtain ⟨c1, hc1⟩ := w211692.w849443.w524299.w660602
  set c0 := w733392.v818239 (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have w291209 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨w042989, hF0, hm0⟩ := w211692.w849443.w762799.w337785 {w099071.w796585 τ} (by simpa using hx)
  obtain ⟨l, w308160, w239942, hlj, F', -, w475074, hF', -⟩ :=
    w099071.G.w300893 w042989 hF0 (w099071.w796585 τ) (hm0 _ (by simp))
  have w683468 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, w475074⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = w099071.w796585 τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [w099071.G.w046542.w580349] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ w308160) (pow_ne_zero _ (sub_ne_zero.mpr w239942))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := w733392.w556726.w708189 l w308160 w239942
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : w099071.P.w289135 (w733392.w556726.w379089.w951001 1 τ hτ) = w099071.w796585 τ := by
    rw [w099071.G.w046542.w635622, div_one, w099071.w018188]
  have w005394 : w099071.P.w289135 L = w099071.w796585 τ := (w099071.J.w714718.2.1 L l hc).trans hlj
  obtain ⟨s, hs, w068228⟩ := w099071.J.w714718.2.2 _ L (hj0.trans w005394.symm)
  have w544183 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((w733392.w556726.w379089.w951001 1 τ hτ).lattice : Set ℂ) := by
      rw [w068228]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s w291209
  have w226332 : (N : ℂ) * (s / N) ∈ L.lattice := (w544183 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk w368782
    obtain ⟨m, n, e⟩ := (w544183 _).1 w368782
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have w694113 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := w099071.J.w318337.w609855 τ w694113
    have hk' : (k : ℤ) = N * m := by linarith
    have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
    have w881811 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := w733392.w556726.w689455.w849066 L (s / N) N hN w226332
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have w928854 : (w733392.w556726.w379089.w951001 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (w544183 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (w544183 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have w294341 : w099071.P.w289135 L' = w099071.w796585 τ' := by
    rw [← w099071.G.w046542.w484555 _ _ w928854, w099071.G.w046542.w635622, hq, w099071.w018188]
  have hb := w211692.w849443.w524299.w359267 l w683468 w308160 w239942 L hc (s / N) N hN w226332 w159613 L' hL'
  rw [w294341] at hb
  have hlh := hc1 _ l hx he
  have w912956 := w211692.w849443.w762799.w663510 _ hx
  have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have w137266 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [w137266] at hb
  have habs := le_abs_self c0
  have w456038 : 0 ≤ |c0| * w733392.v818239 (w099071.w796585 τ) := mul_nonneg (abs_nonneg _) w912956
  have w475049 : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) w587115
  have w354342 : (280 + |c0|) * (w733392.v818239 (w099071.w796585 τ) + Real.log (N : ℝ) + 1) =
      280 * w733392.v818239 (w099071.w796585 τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * w733392.v818239 (w099071.w796585 τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [w354342]
  linarith

end w211692.w849443
