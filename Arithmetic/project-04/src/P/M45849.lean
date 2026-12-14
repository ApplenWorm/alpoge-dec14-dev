import Mathlib
import P.M28223
import P.M45796
import P.M81519
import P.M11158
import P.M72940
import P.M05344
import P.M15608

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w365125

open NumberField IsDedekindDomain

noncomputable section

section w262670

variable {F : Type} [Field F] [NumberField F]

theorem w918742 (m : ℕ) (hm : 0 < m) (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ v' _ w713276
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne v.isMaximal v'.isMaximal
        (fun h => w713276 (HeightOneSpectrum.ext h))
    · intro v w573381
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact hs v w573381
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h2
  have h3 := Nat.le_of_dvd (pow_pos hm _) h2
  have hpos : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v _
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  rw [← Real.log_prod hpos, ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun v w573381 => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos v w573381).symm)
  · exact_mod_cast h3

theorem w068946 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ((FinitePlace.mk v) x)⁻¹ =
      ((-(WithZero.log (v.valuation F x)) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ w573381]
  have : (WithZero.unzero w573381).toAdd = WithZero.log (v.valuation F x) := by
    revert w573381
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this]
  push_cast
  rw [Real.log_inv, Real.log_zpow]
  ring

end w262670

section Cyclic

theorem w858032 {G : Type*} [AddCommGroup G] (g : G) (N : ℕ) (hg : addOrderOf g = N)
    (hN : 0 < N) (H : AddSubgroup G) (hH : H ≤ AddSubgroup.zmultiples g) :
    H = AddSubgroup.zmultiples ((N / Nat.card H) • g) := by
  have hcg : Nat.card (AddSubgroup.zmultiples g) = N := by rw [Nat.card_zmultiples, hg]
  have : Finite (AddSubgroup.zmultiples g) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hH)
  have hdvd : Nat.card H ∣ N := hcg ▸ AddSubgroup.card_dvd_of_le hH
  obtain ⟨k, hk⟩ := hdvd
  have hα : 0 < Nat.card H := Nat.card_pos
  have w306636 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have w624311 : N / Nat.card H = k := by rw [hk, Nat.mul_div_cancel_left _ hα]
  rw [w624311]
  have hcard : Nat.card (AddSubgroup.zmultiples (k • g)) = Nat.card H := by
    rw [Nat.card_zmultiples, addOrderOf_nsmul' g w306636.ne', hg, hk,
      Nat.gcd_eq_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ w306636]
  have : Finite (AddSubgroup.zmultiples (k • g)) := Nat.finite_of_card_ne_zero (by omega)
  refine AddSubgroup.eq_of_le_of_card_ge (H := H) ?_ hcard.le
  intro x hx
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hH hx)
  have h0 : (Nat.card H) • (j • g) = 0 := by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨j • g, hx⟩)
    exact congrArg Subtype.val this
  have h1 : ((Nat.card H : ℤ) * j) • g = 0 := by
    rw [mul_zsmul, natCast_zsmul]; exact h0
  have h2 : ((Nat.card H : ℤ) * (k : ℤ)) ∣ (Nat.card H : ℤ) * j := by
    have := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr h1
    rw [hg, hk] at this
    exact_mod_cast this
  have h3 : (k : ℤ) ∣ j := (mul_dvd_mul_iff_left (by exact_mod_cast hα.ne')).mp h2
  obtain ⟨t, rfl⟩ := h3
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, by rw [mul_comm, mul_zsmul, natCast_zsmul]⟩

end Cyclic

end

end w733392.F.w365125

namespace w733392.F.w365125
open w733392

open NumberField IsDedekindDomain

noncomputable section

theorem w451559 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem w854779 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (t : F)
    (h : v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1) :
    v.valuation F t < 1 ∨ v.valuation F (1 - t) < 1 ∨ v.valuation F t⁻¹ < 1 := by
  rcases lt_trichotomy (v.valuation F t) 1 with h1 | h1 | h1
  · exact Or.inl h1
  · right; left
    have h2 : v.valuation F (1 - t) ≠ 1 := by
      rcases h with h | h
      · exact absurd h1 h
      · exact h
    have h3 : v.valuation F (1 - t) ≤ 1 := by
      have := (v.valuation F).map_sub 1 t
      rw [map_one, h1, max_self] at this
      exact this
    exact lt_of_le_of_ne h3 h2
  · right; right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1

theorem w610463 (F : Type) [Field F] [NumberField F] (t : F) (m : ℕ) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hB1 : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F (1 - t) < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hC : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t⁻¹ < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B) :
    w475315 F t ≤ Real.log m + 3 * B / (Module.finrank ℚ F : ℝ) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w496657 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  unfold w475315 w351889
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
    if v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1
    with hf
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset) (by simp)]
    set s := hfin.toFinset with hs
    have w373821 : ∀ v ∈ s, v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 := by
      intro v w573381
      rw [hs, Set.Finite.mem_toFinset, Function.mem_mulSupport] at w573381
      by_contra hcon
      exact w573381 (by rw [hf]; simp only [hcon, if_false])
    have w728137 : ∏ v ∈ s, f v = ∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.prod_congr rfl (fun v w573381 => by rw [hf]; simp only [w373821 v w573381, if_true])
    have w713276 : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      intro v _
      exact_mod_cast
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
    rw [w728137, Real.log_prod w713276]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => (m : 𝓞 F) ∈ v.asIdeal)]
    set s2 := s.filter (fun v => ¬ (m : 𝓞 F) ∈ v.asIdeal) with w344415
    have h1 := w918742 m hm (s.filter (fun v => (m : 𝓞 F) ∈ v.asIdeal))
      (fun v w573381 => (Finset.mem_filter.mp w573381).2)
    have hsA := hA (s2.filter (fun v => v.valuation F t < 1))
      (fun v w573381 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp w573381).1).2, (Finset.mem_filter.mp w573381).2⟩)
    have hsB := hB1 (s2.filter (fun v => v.valuation F (1 - t) < 1))
      (fun v w573381 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp w573381).1).2, (Finset.mem_filter.mp w573381).2⟩)
    have hsC := hC (s2.filter (fun v => v.valuation F t⁻¹ < 1))
      (fun v w573381 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp w573381).1).2, (Finset.mem_filter.mp w573381).2⟩)
    rw [Finset.sum_filter] at hsA hsB hsC
    have h2 : ∑ v ∈ s2, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ s2, ((if v.valuation F t < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F (1 - t) < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F t⁻¹ < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v w573381
      have hb := w854779 v t (w373821 v (Finset.mem_filter.mp w573381).1)
      have h0 := w451559 v
      rcases hb with h | h | h
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    rw [div_le_iff₀ hd]
    have : (Real.log m + 3 * B / (Module.finrank ℚ F : ℝ)) * (Module.finrank ℚ F : ℝ) =
        (Module.finrank ℚ F : ℝ) * Real.log m + 3 * B := by
      field_simp
    rw [this]
    linarith
  · rw [finprod_of_infinite_mulSupport hfin, Real.log_one, zero_div]
    have : 0 ≤ 3 * B / (Module.finrank ℚ F : ℝ) := by positivity
    linarith

end

end w733392.F.w365125

namespace w733392.F.w365125

open w733392 w733392.F NumberField IsDedekindDomain

noncomputable section

section Frames

variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem w405141 [CharZero K] (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w660704 [CharZero K] (fr : Frame W) : fr.w081232.lam = 1 - fr.lam := by
  have h1 := w405141 fr
  have w860464 : fr.e 0 - fr.e 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have he : fr.w081232.e = ![fr.e 1, fr.e 0, fr.e 2] := by
    funext i
    fin_cases i <;> simp [Frame.w081232, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem w011097 [CharZero K] (fr : Frame W) : fr.w273695.lam = fr.lam⁻¹ := by
  have he : fr.w273695.e = ![fr.e 0, fr.e 2, fr.e 1] := by
    funext i
    fin_cases i <;> simp [Frame.w273695, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp

variable [NumberField K]

theorem w246180 (fr : Frame W) : fr.w081232.w467429 = 1 - fr.w467429 :=
  Subtype.ext (by simp [Frame.w467429, w660704])

theorem w782716 (fr : Frame W) : fr.w273695.w467429 = fr.w467429⁻¹ :=
  Subtype.ext (by simp [Frame.w467429, w011097])

theorem w229702 (fr : Frame W) : v818239 fr.w467429 = v818239 fr.lam :=
  (w733392.G.w223337 (w646443 W) (AlgebraicClosure K) (algebraMap (w646443 W) (AlgebraicClosure K))
    fr.w467429).symm

end Frames

theorem w529486 {F : Type} [Field F] [NumberField F] (x : F) :
    v818239 (1 - x) ≤ v818239 x + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) x
  rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank, w733392.G.w373690,
    w733392.G.w373690] at h
  nlinarith

theorem w845312 {F : Type} [Field F] [NumberField F] (x : F) : v818239 x⁻¹ = v818239 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_inv x
  rw [w733392.G.w373690, w733392.G.w373690] at h
  exact mul_left_cancel₀ hd.ne' h

theorem w816289
    (w692330 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : w300491 W), w192698 W N T → ∀ (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (w646443 W)))),
        (∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (w646443 W)) ∉ v.asIdeal ∧ v.valuation (w646443 W) fr.w467429 < 1) →
          ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (w646443 W) : ℝ) *
              (2 * v818239 fr.lam + 20 * Real.log (2 * N))) :
    w096868 := by
  intro K _ _ W _ N T hS fr
  have hN : 0 < N := hS.1
  have hd : (0 : ℝ) < Module.finrank ℚ (w646443 W) := by exact_mod_cast Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w271105 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have w275135 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ v818239 fr.lam := by
    rw [← w229702, v818239]
    unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
    split_ifs with h
    · apply Real.log_nonneg
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · simp
  have w203211 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set B : ℝ := 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (w646443 W) : ℝ) *
    (2 * fr.H + 20 * Real.log (2 * N)) with w332491
  have w252779 : ∀ x : ℝ, x ≤ 2 * fr.H →
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (w646443 W) : ℝ) * (x + 20 * Real.log (2 * N)) ≤ B := by
    intro x hx
    rw [w332491]
    apply mul_le_mul_of_nonneg_left (by linarith)
    positivity
  have hB0 : 0 ≤ B := by
    rw [w332491]; unfold Frame.H; positivity
  have key := w610463 (w646443 W) fr.w467429 (2 * N) (by omega) B hB0 ?_ ?_ ?_
  · have : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * N) := by push_cast; rfl
    rw [this] at key
    refine le_trans key (le_of_eq ?_)
    rw [w332491]
    field_simp
    ring
  · intro s hs
    refine le_trans (w692330 K W N T hS fr s hs) (w252779 _ ?_)
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (w646443 W)) ∉ v.asIdeal ∧
        v.valuation (w646443 W) fr.w081232.w467429 < 1 := by
      intro v w573381; rw [w246180]; exact hs v w573381
    refine le_trans (w692330 K W N T hS fr.w081232 s hs') (w252779 _ ?_)
    have h1 : v818239 fr.w081232.lam ≤ v818239 fr.lam + Real.log 2 := by
      rw [← w229702, ← w229702, w246180]; exact w529486 _
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (w646443 W)) ∉ v.asIdeal ∧
        v.valuation (w646443 W) fr.w273695.w467429 < 1 := by
      intro v w573381; rw [w782716]; exact hs v w573381
    refine le_trans (w692330 K W N T hS fr.w273695 s hs') (w252779 _ ?_)
    have h1 : v818239 fr.w273695.lam = v818239 fr.lam := by
      rw [← w229702, ← w229702, w782716]; exact w845312 _
    unfold Frame.H; linarith

end

end w733392.F.w365125

namespace w733392.F.w365125

open w733392 w733392.F NumberField IsDedekindDomain

noncomputable section

section w203615

variable {F : Type} [Field F] [NumberField F]

theorem w818140 (v : HeightOneSpectrum (𝓞 F)) (x : F) : Core.w034681 v x = (FinitePlace.mk v) x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]

theorem w241345 (v : HeightOneSpectrum (𝓞 F)) {x : F} (h : v.valuation F x < 1) :
    Core.w034681 v x < 1 := by
  have h1 := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) h
  rw [map_one] at h1
  show (NumberField.HeightOneSpectrum.adicAbv F v) x < 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem w873852 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (h : (m : 𝓞 F) ∉ v.asIdeal) :
    Core.w034681 v (m : F) = 1 := by
  have h1 : v.valuation F (m : F) = 1 := by
    have : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by simp
    rw [this, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  show (NumberField.HeightOneSpectrum.adicAbv F v) (m : F) = 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def, h1, map_one]
  rfl

theorem w689548 (s : Finset (HeightOneSpectrum (𝓞 F))) (γ : F) (hγ : γ ≠ 0) (c : ℝ)
    (hc : 0 < c) (h : ∀ v ∈ s, Core.w034681 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c)) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (1 / c) * ((Module.finrank ℚ F : ℝ) * v818239 γ) := by
  have w167635 : ∀ v ∈ s, c * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    intro v w573381
    have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.pos_of_ne_zero this
    have hpos : 0 < (FinitePlace.mk v) γ := FinitePlace.pos_iff.mpr hγ
    have h1 := h v w573381
    rw [w818140] at h1
    rw [Real.log_inv]
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_rpow hN] at h2
    linarith
  have hsum : c * ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ v ∈ s, Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum w167635
  have w246726 : Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
    fun a b hab => FinitePlace.mk_eq_iff.mp hab
  have hG := w733392.G.w823403 F (s.map ⟨FinitePlace.mk, w246726⟩) γ
  rw [Finset.sum_map] at hG
  simp only [Function.Embedding.coeFn_mk] at hG
  rw [w733392.G.w373690] at hG
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

theorem w620553 (s : Finset (HeightOneSpectrum (𝓞 F))) (D : Finset ℕ)
    (P : HeightOneSpectrum (𝓞 F) → ℕ → Prop) [∀ v a, Decidable (P v a)]
    (hP : ∀ v ∈ s, ∃ a ∈ D, P v a) (X : ℝ)
    (hX : ∀ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ D.card * X := by
  have h1 : ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v w573381
    obtain ⟨a, ha, hPa⟩ := hP v w573381
    have hnn : ∀ b ∈ D, 0 ≤ (if P v b then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
      intro b _; split_ifs
      · exact w451559 v
      · exact le_refl 0
    have := Finset.single_le_sum hnn ha
    simp only [hPa, if_true] at this
    exact this
  have h2 : ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ _a ∈ D, X := Finset.sum_le_sum hX
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end w203615

theorem w593954 (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hu : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have w911673 : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hG : (N.divisors.card : ℝ) ^ 3 ≤ 64 * N := by exact_mod_cast w733392.G.w013867 N
  rw [← w911673] at hG
  have : (N.divisors.card : ℝ) ^ 3 ≤ (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by
    calc (N.divisors.card : ℝ) ^ 3 ≤ 64 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := hG
      _ = (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this

theorem w146229
    (w101332 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : w300491 W), w192698 W N T → ∀ fr : Frame W, ∀ v : HeightOneSpectrum (𝓞 (w646443 W)),
        Core.w034681 v (2 * (N : w646443 W)) = 1 → Core.w034681 v fr.w467429 < 1 →
        ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.w868153 fr.lam (fr.w915899 N T α) ∈ w646443 W,
          V.w868153 fr.lam (fr.w915899 N T α) ≠ 0 ∧
          Core.w034681 v (⟨V.w868153 fr.lam (fr.w915899 N T α), hγ⟩ : w646443 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            v818239 (V.w868153 fr.lam (fr.w915899 N T α)) ≤ 2 * v818239 fr.lam + 20 * Real.log (2 * N))
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : w300491 W) (hS : w192698 W N T) (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (w646443 W))))
    (hs : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (w646443 W)) ∉ v.asIdeal ∧ v.valuation (w646443 W) fr.w467429 < 1) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (w646443 W) : ℝ) *
        (2 * v818239 fr.lam + 20 * Real.log (2 * N)) := by
  classical
  have hN : 0 < N := hS.1
  set u : ℝ := (N : ℝ) ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have w911673 : u ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hsq : Real.sqrt N = u ^ 3 := by
    rw [← w911673, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hneg : (N : ℝ) ^ (-(1 / 6 : ℝ)) = u⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hd : (0 : ℝ) < Module.finrank ℚ (w646443 W) := by exact_mod_cast Module.finrank_pos
  set Y : ℝ := 2 * v818239 fr.lam + 20 * Real.log (2 * N) with hY
  set X : ℝ := (1 / (u ^ 3 / 2)) * ((Module.finrank ℚ (w646443 W) : ℝ) * Y) with hX
  let P : HeightOneSpectrum (𝓞 (w646443 W)) → ℕ → Prop := fun v α =>
    α ∣ N ∧ ∃ hγ : V.w868153 fr.lam (fr.w915899 N T α) ∈ w646443 W,
          V.w868153 fr.lam (fr.w915899 N T α) ≠ 0 ∧
          Core.w034681 v (⟨V.w868153 fr.lam (fr.w915899 N T α), hγ⟩ : w646443 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            v818239 (V.w868153 fr.lam (fr.w915899 N T α)) ≤ 2 * v818239 fr.lam + 20 * Real.log (2 * N)
  have hP : ∀ v ∈ s, ∃ a ∈ N.divisors, P v a := by
    intro v w573381
    have w287166 : Core.w034681 v (2 * (N : w646443 W)) = 1 := by
      have := w873852 v (2 * N) (hs v w573381).1
      push_cast at this
      exact this
    obtain ⟨α, w984848, w220781⟩ := w101332 K W N T hS fr v w287166 (w241345 v (hs v w573381).2)
    exact ⟨α, Nat.mem_divisors.mpr ⟨w984848, hN.ne'⟩, w984848, w220781⟩
  have w755456 : ∀ a ∈ N.divisors,
      ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X := by
    intro a _
    by_cases w713276 : (s.filter (fun v => P v a)).Nonempty
    · obtain ⟨v0, w961853⟩ := w713276
      obtain ⟨_, hγ, w528902, _, hh⟩ := (Finset.mem_filter.mp w961853).2
      have w649180 : (⟨V.w868153 fr.lam (fr.w915899 N T a), hγ⟩ : w646443 W) ≠ 0 := by
        intro h; apply w528902; exact congrArg Subtype.val h
      have hfb := w689548 (s.filter (fun v => P v a)) ⟨V.w868153 fr.lam (fr.w915899 N T a), hγ⟩ w649180
        (u ^ 3 / 2) (by positivity) (by
          intro v w573381
          obtain ⟨_, hγ', _, hb, _⟩ := (Finset.mem_filter.mp w573381).2
          rw [← hsq]; exact hb)
      have hh' : v818239 (⟨V.w868153 fr.lam (fr.w915899 N T a), hγ⟩ : w646443 W) ≤ Y := by
        rw [← w733392.G.w223337 (w646443 W) (AlgebraicClosure K) (algebraMap (w646443 W) (AlgebraicClosure K))]
        exact hh
      refine le_trans hfb ?_
      rw [hX]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hh' hd.le
    · rw [Finset.not_nonempty_iff_eq_empty] at w713276
      rw [w713276, Finset.sum_empty, hX]
      have w597482 : 0 ≤ Y := by
        have hh : 0 ≤ v818239 fr.lam := by
          rw [← w229702, v818239]
          unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
          split_ifs with h
          · apply Real.log_nonneg
            exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
          · simp
        have : 0 ≤ Real.log (2 * N) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                              linarith)
        rw [hY]; positivity
      positivity
  have hg := w620553 s N.divisors P hP X w755456
  have ht := w593954 N hN
  rw [← hu] at ht
  refine le_trans hg ?_
  have w966046 : 0 ≤ X := by
    have := w755456 1 (Nat.mem_divisors.mpr ⟨one_dvd N, hN.ne'⟩)
    exact le_trans (Finset.sum_nonneg (fun v _ => w451559 v)) this
  calc (N.divisors.card : ℝ) * X ≤ 4 * u ^ 2 * X := mul_le_mul_of_nonneg_right ht w966046
    _ = 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (w646443 W) : ℝ) * Y := by
      rw [hneg, hX]
      field_simp
      ring

end

end w733392.F.w365125
