module
public import P.M29124
public import P.M03453
public import P.M07945
public import P.M38826
public import P.M20407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w426205

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w592601 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) (d • b) = (c : ℝ) * d * w081091 n a b := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w001316 (c : ℝ≥0) (P : w189047) (h η : ℝ) : (c • P).w321324 h η = c • P.w321324 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [w189047.w321324, hμ]

theorem w431797 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.w099495 w hX
  have h2 := J'.w099495 w hX
  have h3 := J.w366186 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have w076856 : 0 ≤ E := by
    have := sc.w126749
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    positivity
  have hG : (c : ℝ) ^ 2 * w081091 sc.n a a + (d : ℝ) ^ 2 * w081091 sc.n b b -
      2 * (c * d * w081091 sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * w081091 sc.n a a = w081091 sc.n (c • a) (c • a) := by
      rw [w592601]; ring
    have e2 : (d : ℝ) ^ 2 * w081091 sc.n b b = w081091 sc.n (d • b) (d • b) := by
      rw [w592601]; ring
    have w694113 : (c : ℝ) * d * w081091 sc.n a b = w081091 sc.n (c • a) (d • b) := by
      rw [w592601]
    rw [e1, e2, w694113, hcd]
    ring
  have w469865 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * w225675 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * w225675 (J'.Y X) ^ 2 - 2 * (c * d * w530770 (J.Y X) (J'.Y X)) := by
    have hip : w530770 (c • J.Y X) (d • J'.Y X) = c * d * w530770 (J.Y X) (J'.Y X) := by
      rw [w335579]
    rw [← hip]
    unfold w530770
    rw [w889675, w889675]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have w579870 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have w924906 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt w076856, w469865]
    have w456038 : (c : ℝ) ^ 2 * w225675 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (w081091 sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have w475049 : (d : ℝ) ^ 2 * w225675 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (w081091 sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have w303567 : (c : ℝ) * d * (w081091 sc.n a b - E) ≤ c * d * w530770 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 w579870)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 w579870) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem w223940 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {Q : ℕ} [NeZero Q],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    w683295 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc Q ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∃ w196975 : ∀ x : w386538 Φ β r, w.w514595 sc Q ((w183633 h η β r k₀ x).w321324 h η),
        w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (J x).tow223076.tow889322))
          (v173046.w782227 (2 * r : ℝ≥0) w196975)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc Q _ hN hR hlo w974735 J
  have w196975 : ∀ x : w386538 Φ β r, w.w514595 sc Q ((w183633 h η β r k₀ x).w321324 h η) := fun x =>
    Classical.choice ((hR.w746093 _ (w594188 hN x)).1 Q hlo w974735)
  refine ⟨w196975, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (w288658 β r : ℝ≥0) with w782590
  set w040329 : w386538 Φ β r → ℝ≥0 := fun x => ((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : w369767 fun o (x : w386538 Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := w834876.1 hX'
  have w722820 : (w889322.smul ρ (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X =
      w381257 Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • w381257 _ _ = _
    rw [w368836.w024786]
    rfl
  have w594193 : (v173046.w782227 (2 * r : ℝ≥0) w196975).Y X = w381257 Finset.univ fun x => w040329 x • (w196975 x).Y fun o => X o x := rfl
  rw [w722820, w594193]
  have hfx : ∀ (x : w386538 Φ β r) (t : ℝ≥0) (y : w.A.M.F), v050344 (fun o => X o x) y → y.v463997 = 0 →
      v050344 (fun o => X o x) (t • y) ∧ (t • y).v463997 = 0 := fun x t y hy hm =>
    ⟨(w140289 _).1.smul t _ hy, by rw [w560912.w064075, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := w128442 w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => w040329 x • (w196975 x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (w040329 x) _ ((w196975 x).fix _ (hu x)) ((w196975 x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w076856 : 0 ≤ E := by have := sc.w126749; positivity
  have w401770 : (0 : ℝ) ≤ ρ := ρ.2
  have w799714 : ∀ x, (w040329 x : ℝ) ≤ ρ := by
    intro x
    have hle : w040329 x ≤ ρ := by
      rw [hcx, w782590]
      dsimp only
      unfold w288658
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have w776071 : ∀ x, dist (ρ • (J x).Y fun o => X o x) (w040329 x • (w196975 x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (w772776 (β := β) h η k₀ x).w321324 h η = w040329 x • (w183633 h η β r k₀ x).w321324 h η := by
      rw [← w001316, ← w001316, w671271 hN x]
    refine (w431797 (J x) (w196975 x) ρ (w040329 x) hrel (hu x)).trans ?_
    have := w799714 x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (w040329 x • (w196975 x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (w386538 Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (w386538 Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (w040329 x • (w196975 x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (w776071 x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.w174030
  have w404670 : 0 < sc.T := by linarith
  have w525367 : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he w404670.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have w036893 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := w525367
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have w846707 : 0 < t := Real.rpow_pos_of_pos w404670 _
  have w000344 : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w579674 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt w846707.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.w350050.1
    linarith
  have w032394 : w648824.v670591 sc 1 = t⁻¹ := by
    unfold w648824.v670591
    rw [ht, ← Real.rpow_neg w404670.le]
    norm_num
  have w462631 : 2 * Real.sqrt E ≤ w648824.v670591 sc 1 := by
    rw [w032394]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← w000344, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have w646646 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by positivity
  have hfin : dist (w381257 Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (w381257 Finset.univ fun x => w040329 x • (w196975 x).Y fun o => X o x) ^ 2 ≤
      ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = w288658 β r := by simp [w782590]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * w648824.v670591 sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) ^ 2 =
        (Fintype.card (w386538 Φ β r) : ℝ) * ((ρ : ℝ) * w648824.v670591 sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt w646646, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk w646646
  have hr0 : 0 ≤ (w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    have : 0 ≤ w648824.v670591 sc 1 := by rw [w032394]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end w920300.v468098.w426205
