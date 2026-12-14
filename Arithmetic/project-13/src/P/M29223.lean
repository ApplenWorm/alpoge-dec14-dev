import P.M50448
import P.M27158

noncomputable section
namespace w439130.v274497
open NumberField IsDedekindDomain NNReal

namespace w088899

private lemma w680703 {e e' : ℝ≥0} (he : e ≠ 0) (w681963 : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal w681963 x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def w884432 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma w148252 (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (w884432 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (w884432 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (w884432 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have w029106 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(w884432 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (w884432 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero w029106), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (w884432 (A := A) Q) Q z, map_pow,
    w680703 (HeightOneSpectrum.absNorm_ne_zero (w884432 (A := A) Q)) _ w029106
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma w845374 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end w088899

open w088899 in
theorem w492531 : w088899 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => w845374 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := w148252 (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (w884432 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end w439130.v274497

end

namespace w439130.v274497

open NumberField IsDedekindDomain

namespace w031864

theorem w059619 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem w026856 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end w031864

open w031864 in
theorem w351971 : w031864 := by
  intro F _ _ P
  obtain ⟨q, hq, w669221, hmem, hle⟩ := w026856 P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [w059619]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr w669221
  · rw [w059619]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end w439130.v274497

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

namespace w601188

theorem w985936 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem w284664 {F : Type} [Field F] [NumberField F] (w498694 : w215768)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(w498694 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem w030674 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w498694 : w215768) (w586463 : w031864) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (w758209 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, w158248, -, w419551⟩ := w586463 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with w902749
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) w419551
  set E : ℝ := Real.exp (e P * Real.log N) with w730890
  have w639603 : P (algebraMap k F π) * E = 1 := by
    rw [w730890, ← he]; exact w284664 w498694 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, w639603, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have w877104 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have w728137 : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (w985936 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq w877104 w158248
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have w424931 : P (y * algebraMap k F π) * N ≤ P 1 :=
        (w498694 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at w424931
      have w351366 : Real.exp (w758209 d x₀ e P) = E * N⁻¹ := by
        simp only [w758209, h, hc, and_self, ite_true]
        rw [← w902749, w730890, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [w351366, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right w424931 (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have w351366 : w758209 d x₀ e P = e P * Real.log N := by
        simp only [w758209, h, hc, ite_true, ite_false]; ring
      rw [w351366, ← w730890, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (w985936 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have w921895 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have w351366 : Real.exp (w758209 d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [w758209, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log w921895,
        Real.exp_log hpos, ← w902749, w730890]
      ring
    rw [hmax] at hA
    rw [w351366, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end w601188

open w601188 in
theorem w588719 : w601188 := by
  intro w982678 w498694 w586463 w777375 w328628 hTS w147088 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (w982678 k F (algebraMap k F)).1
  choose π hπ using (w982678 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : w797040 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := w147088 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, w758209 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := w328628 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (w647290 x₀ + w836812 F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (w647290 x₀ + w836812 F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' w820497 w691869 hc hsym
    have hw' : w' = w P := (w982678 k F (algebraMap k F)).2.1 P w' (w P) w820497 (hw P)
    subst hw'
    have w452736 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := w777375 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) w691869 hc hsym
    exact w030674 w498694 w586463 d x₀ (v739766 x₀ u) e P (π (w P)) ((map_ne_zero _).2 w452736) rfl hA hB

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open Polynomial NumberField Module w439130.One

private theorem w627330 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : v739766 x₀ (π • u) = algebraMap k F π * v739766 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [v739766]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem w467526 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    w481404 t (π • u) f = π * w481404 t u f := by
  simp only [w481404, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem w725972 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : w481404 t u f = 0 := by
  simp only [w481404, h, div_zero]

private theorem w495258 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem w789708 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (w495258 v)

theorem w254838 : w127685 := by
  intro hSB w498694 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 w953168 hπ w691869 hc hint
  obtain ⟨m, hm, w106157⟩ := w953168
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have w595136 : 0 < N := zero_lt_one.trans hN1
  have w059498 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have w378614 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have w721173 : P (v739766 x₀ u) * P (algebraMap k F π) = P (v739766 x₀ (π • u)) := by
    rw [w627330, map_mul, mul_comm]
  by_cases w452736 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [w452736]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (w059498 _) (w059498 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have w772612 : w π = N⁻¹ := by
    rw [(w498694 k w).1 π w452736, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := w691869 π
  have hbound : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (w481404 (w913974 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [w467526, w106157]
    refine pow_le_one₀ (w378614 _) ?_
    by_cases ha : MvPolynomial.aeval (w913974 k d x₀) f = 0
    · simp [w725972 _ _ _ ha]
    have h := hint f hf ha
    set L := w481404 (w913974 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (w789708          w o) (w378614 _) w595136.le
            _ = N := mul_one N
    rw [map_mul, w772612]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 w595136.le)
      _ = 1 := inv_mul_cancel₀ w595136.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (w495258 P)) hbound
  refine ⟨by rw [w721173]; exact h1, fun q hq w877104 w158248 => ?_⟩
  obtain ⟨w536068, h2b⟩ := h2 q hq w877104 w158248
  refine ⟨by rw [w721173]; exact w536068, fun hx => ?_⟩
  rw [w721173]
  have w499776 : P (d.factorial : F) = 1 :=
    w439130.v274497.w559890 F P.1 q d.factorial hq (w495258 P) w158248
      (by rw [hq.dvd_factorial, not_le]; exact w877104)
  have w986794 : w (d.factorial : k) = 1 := by
    have h := w106157 (d.factorial : k)
    rw [map_natCast, w499776] at h
    exact (pow_eq_one_iff_of_nonneg (w378614 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [w106157, map_mul, w772612]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 w595136.le) (w378614 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 w595136.le)
      _ = 1 := inv_mul_cancel₀ w595136.ne'
  intro f hf ha
  have w472461 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f) =
      order w (MvPolynomial.aeval (w913974 k d x₀) f) := by
    have w713276 : (d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have w573381 := (w498694 k w).1 _ w713276
    rw [map_mul, map_pow, w986794, one_pow, one_mul, (w498694 k w).1 _ ha] at w573381
    have := zpow_right_injective₀ w595136 hN1.ne' w573381
    omega
  refine ⟨order w (MvPolynomial.aeval (w913974 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [w106157, (w498694 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [w467526, w106157, show π * w481404 (w913974 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (w913974 k d x₀) f) : k) =
            π * (w481404 (w913974 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f) : k)) by
          rw [w472461]; ring,
      map_mul, w772612]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 w595136.le) (w378614 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 w595136.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end w439130.v274497

end
