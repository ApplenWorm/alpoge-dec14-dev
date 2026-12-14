module
public import P.M44785
public import P.M52545

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466 w357961.w080701.w063112 w357961.w080701.v724198

variable (w : w178017)

theorem w551062 (hW : w356041) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    w883580.Cone.v296260 P n a = w604244 n a := by
  unfold w883580.Cone.v296260 w604244
  refine Finset.sum_congr rfl fun i _ => ?_
  have w469651 : w883580.v036057 P (a i) = a i := by
    funext μ
    unfold w883580.v036057
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [w469651]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have w579418 : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := w579418 μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (w579418 μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := w579418 μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem w876483 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : w131897 → ZMod m) (Q : w131897 → Fin (q / m)), w369767 (v908891 E Q) ∧ w239044 ((m : ℝ) / q) E (w136914 X) ∧
      v780494 (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, w089491, -, hpr⟩ := w528022 hm hX (w873154 hX.1)
  refine ⟨E, Q, w089491, ⟨w812984 w089491, le_trans (w344807 ?_) hpr⟩, le_trans (w344807 ?_) hpr⟩
  · intro ω w713276
    contrapose! w713276
    show E ω = ((w136914 X ω : ℤ) : ZMod m)
    rw [w713276]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω w713276
    contrapose! w713276
    have w573381 : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := w713276
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast w573381

theorem w612601 {K : Type} [Field K] (W : w058570 K) {q m : ℕ} [NeZero q] [NeZero m] (E : w131897 → ZMod m)
    (Q : w131897 → Fin (q / m)) :
    w851296 W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = w851296 W (v908891 E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [v908891, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have w573381 := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at w573381
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) w573381
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) w573381
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [v908891, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem w178017.w760780 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Δ : Type} {Z : w131897 → Δ}
    (w478534 : Indep E Z) : w530770 (w851296 (w.A.res P) (v908891 E Z)) (w.v439092 P n a E) = w883580.Cone.v296260 P n a := by
  unfold w178017.v439092
  rw [dif_pos hP]
  have hL : Loc (v908891 E Z) := Loc.v908891 w478534.1 w478534.2.1
  rw [← (w.core P).w740514 hL, ((w.core P).w870966 _ _).1]
  exact w883580.Cone.w186632 (w.sys P hP) ha hE w478534

theorem w569581 {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : w176568 τ₀ T ≤ 2 * e / T := by
  have w404670 : 0 < T := by linarith
  have w251178 : e * T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ w404670]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := w116633 h0 hτ2
  have w951511 : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ w404670.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold w176568
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem w178017.w514595.w331730 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) →
      dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) ≤ sc.e) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) ≤ sc.e ∧
      |w530770 (w851296 (w.A.res P) X) (w.v439092 P sc.n a E) - w604244 sc.n a| ≤
        (w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.w487912
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have hτ := sc.w282656
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w006016 : sc.lo ≤ P := (sc.w694196 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
  have w046396 := J.hat
  have w239805 := sc.w840497
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one w404670]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have w125084 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, w398590, w089491, w515585, w587630⟩ := w876483 hX w125084
  have w551961 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (w515585.mono w551961), ?_⟩
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have w167591 : Indep E w398590 := (w250976.mp w089491).2.2
  have w141339 := w.w760780 P w134757 J.w321324 (w812984 w089491) w167591
  rw [w551062 w.w012600 P J.w321324.1 J.supp w006016, ← w612601 (w.A.res P) E w398590] at w141339
  have w286708 : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (w398590 ω : ℕ) : ℕ) : ZMod q)) :=
    w089491.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.w221366
  have w267994 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ w404670]; nlinarith
  have w807921 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) w267994 4
  have w491949 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have w628694 := w545772 (w.A.res P) hX.1 w286708 w587630 w491949 hcard
  have w596599 := w569581 hT he he1 (by positivity) (le_trans w551961 w239805)
  have hnc : w225675 (w.v439092 P sc.n a E) ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) 0
    have w860464 : dist (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (w515585.mono w551961)
    have hr : w225675 (w.A.w420401 P (J.Y X)) = w225675 (J.Y X) := v746865.w466093 P _
    have hc0 : w225675 (w.v439092 P sc.n a E) = dist (w.v439092 P sc.n a E) 0 := rfl
    have hr0 : w225675 (w.A.w420401 P (J.Y X)) = dist (w.A.w420401 P (J.Y X)) 0 := rfl
    linarith
  have habs := w357961.w903466.w366186 (w.v439092 P sc.n a E) (w851296 (w.A.res P) X)
    (w851296 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (w398590 ω : ℕ) : ℕ) : ZMod q))
  rw [w044525 (w.v439092 P sc.n a E), w044525 (w.v439092 P sc.n a E), w141339] at habs
  have hd : dist (w851296 (w.A.res P) X)
      (w851296 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (w398590 ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * w176568 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := w628694
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have w190548 : 0 ≤ w225675 (J.Y X) + sc.e := by have := w603083 (J.Y X); linarith
  calc _ ≤ w225675 (w.v439092 P sc.n a E) * dist (w851296 (w.A.res P) X)
        (w851296 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (w398590 ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg w190548

end w883580
