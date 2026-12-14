import P.M83199
import P.M92195
import P.M17460
import P.M95089
import P.M98630

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace w439130.w705092.w151119.w502704
open w541206 w280584

variable {R : Type} [CommRing R]

private lemma v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma w440748 {f : R⸨X⸩} (hf : f ∈ w649148 R) :
    LaurentSeries.derivative R f ∈ w649148 R := by
  rw [w467739] at hf ⊢
  intro n hn
  rw [v544131]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma v560718 {a b : R⸨X⸩} (ha : a ∈ w649148 R) (hb : b ∈ w649148 R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (w438592.w226772.w885059.v269615 a b)
  simp only [HahnSeries.coeff_add] at h
  rw [w258411 (w440748 ha) hb, w258411 ha (w440748 hb),
    v544131, v544131, v544131] at h
  simpa using h

private lemma w130676 {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma w306198 {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← w795580, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma w119988 {G : w042895 R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : w863326 G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ w649148 R := fun j => w467739.2 (h.2.1 j).2
  have hρ : ρ ∈ w649148 R := w467739.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [w130676, Pi.smul_apply, smul_eq_mul, w466165, HahnSeries.coeff_sub] at h1
  rw [w258411 (hX _) (w440748 (hX _)),
    w258411 (hX _) (w440748 (hX _)),
    w258411 hρ (w853576 _ _ hX), w470548 _ _ hX,
    v544131, v544131] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma w880415 (hR : IsField R) {δ : ℕ} {G : w042895 R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : w863326 G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ w649148 R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ v110816 Y = v110816 X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ w649148 R := fun j => w467739.2 (h.2.1 j).2
  obtain ⟨z, hz, w861617⟩ := w152750 (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [w752861]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) w861617
    simp only [w258411 (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with w428303
  have hu : u ∈ w649148 R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [w428303, w258411 (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [w258411 hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [w428303, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, w861617, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, w882352.w082481 X u hunit huX, fun l => ?_⟩
  · simp only [w428303]
    rw [mul_assoc, mul_comm z, w861617, mul_one]
  · rw [w306198 hG, h.1, mul_zero]
  · simp only
    rw [v560718 hu (hX _), v560718 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← w119988 h l]
    ring

private lemma w274748 (cells : w541206.v476208.v174840) {G : w042895 R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ w649148 R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ w649148 R ∧ (Y' l).coeff 0 = x l)
    (w413901 : Y i = algebraMap R R⸨X⸩ (x i)) (w038950 : Y' i = algebraMap R R⸨X⸩ (x i))
    (w897560 : aeval Y G = 0) (w787985 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), w575226 μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [w752861, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ w649148 R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), w575226 μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z w512847 w322687
    obtain ⟨Ψ, ⟨hΨ, w198739⟩, -⟩ := cells.w930249.w168787 R w322687.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [w467739.1 (w512847 j).1 n h]; simp [h.ne]
        · rw [(w512847 j).2]; simp)
    exact ⟨_, Ψ, hΨ, w198739⟩
  obtain ⟨μ, Ψ, hΨ, w198739⟩ := param Y hY hj
  obtain ⟨μ', w306442, w795795, w374925⟩ := param Y' hY' hj'
  have w727006 := cells.w930249.w700253 R
  have hsymm := ((w727006.2 μ).2 Ψ hΨ).1
  have hΦ := ((w727006.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' w306442 w795795
  set Φ := Ψ.symm.trans w306442 with w868421
  have w064575 : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have w707455 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, w064575, ← w198739, w868421, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, w374925]
    ring
  have w334834 : Φ (Y i) = Y' i := by rw [w413901, w064575, w038950]
  have w893981 : ∀ l, Φ (Y l) ∈ w649148 R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (w467739.1 (hY l).1)
    refine ⟨w467739.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, w539536.w391422 G _ Y' k (fun l => (w893981 l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(w893981 k).2, (hY' k).2]) ?_ w787985 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact w334834
    · exact w707455
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [w897560, map_zero] at this
    exact this.symm
  · rw [w470548 _ _ (fun l => (w893981 l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (w893981 l).2
    rw [this]
    exact hk

private lemma w782764 (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma w709996 (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem w942609 (cells : w541206.v476208.v174840) (hR : IsField R) {δ : ℕ} {G : w042895 R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : w863326 G x X ρ) (hX' : w863326 G x X' ρ') (hx : x ≠ 0) (hg : w466165 G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), w575226 μ Φ ∧
      (v110816 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = v110816 X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, w413901, w897560, w984246, w776505⟩ := w880415 hR hG hX i hi
  obtain ⟨Y', hY', w038950, w787985, w228744, w518336⟩ := w880415 hR hG hX' i hi
  obtain ⟨e1, e2, w694113, w033666⟩ := w782764 i
  obtain ⟨hl, h12, w574193, w254759⟩ := w709996 i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), w575226 μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, w481842⟩ := this
    have w428092 := w882352.w249035 Y Φ (fun l => by
      have := hΦ 0 (Y l) (w467739.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← w984246, w428092, ← w228744]
    exact congrArg v110816 w481842
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r w512847 hZc
    have hci : (Z i).coeff 1 = 0 := by rw [w512847, w752861]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [w694113, w033666, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have w401770 : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have w475158 : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ w413901 w776505
  obtain ⟨a', b', -⟩ := rel Y' _ w038950 w518336
  have w303175 := (mul_eq_zero.1 d).resolve_left w401770
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at w303175
        exact (mul_eq_zero.1 w303175).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine w274748 cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm w254759 hY hY' w413901 w038950 w897560 w787985
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero w401770 h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero w475158 h1 a'.symm
  · refine w274748 cells (i := i) (j := i + 1) (k := i + 2) hl h12 w574193 hY hY' w413901 w038950
      w897560 w787985 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero w401770 h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero w475158 h2 b'.symm

end w439130.w705092.w151119.w502704
