import P.M81933

noncomputable section
namespace w439130.w078010.w973124.w262670
open NumberField w439130.V w439130.v274497 w439130.w078010 Real

section Sign
variable {F : Type} [Field F]
theorem w613892 (w : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0)
    (hu₁ : w u ≤ 1) {e : ℤ}
    {δ : ℕ} (hδ : δ ≤ 1) (h₁ : w (x * u ^ (-e)) ≤ 1) (h₂ : w (u ^ (e + δ) / x) ≤ 1) :
    (0 ≤ e → w x ≤ 1) ∧ (e < 0 → 1 ≤ w x) := by
  have ha : 0 < w u := w.pos hu
  have hxp : 0 < w x := w.pos hx
  rw [map_mul, map_zpow₀, zpow_neg] at h₁
  rw [map_div₀, map_zpow₀, div_le_one hxp] at h₂
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hp : 0 < w u ^ e := zpow_pos ha e
    have : w x ≤ w u ^ e := by
      have := mul_le_mul_of_nonneg_right h₁ hp.le
      rwa [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one, one_mul] at this
    exact this.trans (zpow_le_one₀ ha hu₁ he)
  · exact (one_le_zpow_of_nonpos₀ ha hu₁ (by omega)).trans h₂
end Sign

section w262670
variable {F : Type} [Field F] [NumberField F]
theorem w320726 {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v x) + ∑ᶠ w : FinitePlace F, log (w x) = 0 := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => log (w x)) ⊆ hfin.toFinset :=
      fun w hw => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    exact fun h1 => hw (by simp [h1])
  have w117265 : Function.mulSupport (fun w : FinitePlace F => w x) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  have h := congrArg log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ w117265] at h
  rw [log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by simpa using hx))
    (Finset.prod_ne_zero_iff.2 fun w _ => by simpa using hx), log_prod fun v _ =>
        pow_ne_zero _ (by simpa using hx),
    log_prod fun w _ => by simpa using hx, log_one] at h
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simpa [log_pow] using h

theorem w967902 {x : F} (hx : x ≠ 0) (g : FinitePlace F → ℝ)
    (hg : ∀ w, w x = 1 → g w = 0) :
    (Function.support g).Finite :=
  (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw (hg w h)

theorem w036178 {r : ℝ} (hr : 0 < r) (q : Prop) [Decidable q] (hq : (q → r ≤ 1) ∧ (¬ q → 1 ≤ r))
    (e t : ℕ) :
    log (r ^ (if q then e + t else e)) = e * log r - t * log⁺ r⁻¹ := by
  rw [posLog_apply, log_inv]
  split_ifs with h
  · have : log r ≤ 0 := log_nonpos hr.le (hq.1 h)
    rw [log_pow, max_eq_right (by linarith)]; push_cast; ring
  · have : 0 ≤ log r := log_nonneg (hq.2 h)
    rw [log_pow, max_eq_left (by linarith)]; ring

theorem w542207 {φ : Type} {x : F} (hx : x ≠ 0) (p : φ → Prop) [DecidablePred p] (e t : ℕ)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (ha : ∀ v, (p (a v) → v x ≤ 1) ∧ (¬ p (a v) → 1 ≤ v x))
    (hb : ∀ w, (p (b w) → w x ≤ 1) ∧ (¬ p (b w) → 1 ≤ w x)) :
    w136331 (fun f => x ^ (if p f then e + t else e)) a b = t * Height.logHeight₁ x := by
  have h0 : ∀ {r : ℝ}, r = 1 → log r = 0 := fun h => by simp [h]
  have hinf : ∀ v : InfinitePlace F, log (v (x ^ (if p (a v) then e + t else e))) =
      e * log (v x) - t * log⁺ (v x⁻¹) := fun v => by
    rw [map_pow, map_inv₀]; exact w036178 (InfinitePlace.pos_iff.2 hx) _ (ha v) e t
  have hfin : ∀ w : FinitePlace F, log (w (x ^ (if p (b w) then e + t else e))) =
      e * log (w x) - t * log⁺ (w x⁻¹) := fun w => by
    rw [map_pow, map_inv₀]; exact w036178 (FinitePlace.pos_iff.2 hx) _ (hb w) e t
  have s1 := w967902 hx (fun w => (e : ℝ) * log (w x)) fun w h => by simp [h]
  have s2 := w967902 hx (fun w => (t : ℝ) * log⁺ (w x⁻¹)) fun w h => by simp [map_inv₀, h]
  have hpf := w320726 hx
  have hh := Height.logHeight₁_inv x
  rw [logHeight₁_eq] at hh
  unfold w136331
  simp only [hinf, hfin]
  rw [finsum_sub_distrib s1 s2, ← mul_finsum _ _, ← mul_finsum _ _]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hh]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (e * log (v x)) = e * ∑ v : InfinitePlace F,
      (v.mult : ℝ) * log (v x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (t * log⁺ (v x⁻¹)) = t * ∑ v : InfinitePlace F,
      (v.mult : ℝ) * log⁺ (v x⁻¹) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e1, e2]
  linear_combination (-(e : ℝ)) * hpf

theorem w230933 {s : ℕ} {x : Fin s ⊕ Fin 0 → F}
    {V : Matrix (Fin s) (Fin s ⊕ Fin 0) F} (hs : 0 < s)
    (hx : ∀ l, x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) {X : ℝ} (hX : 0 ≤ X) :
    w282082 x V X := by
  have key : ∀ l, Matrix.vecMul (x ∘ Sum.inl) V l / x l = 1 := by
    rintro (j | k)
    · simp only [Matrix.vecMul, dotProduct, Function.comp, hV, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact div_self (hx _)
    · exact k.elim0
  refine ⟨x ∘ Sum.inl, fun h => hx (.inl ⟨0, hs⟩) (congrFun h ⟨0, hs⟩), fun w =>
      ⟨0, ?_, fun l => ?_⟩,
    fun w l => ?_⟩
  · simp
  · simp [key l]
  · rw [key l, map_one]
    exact one_le_exp_iff.mpr hX
end w262670

theorem v708517 (K W n s : ℕ) (hn : n ≤ K) (hs : s ≤ n) (h1 : 1 ≤ n) (hW : (K + 1) ^ K ≤ W) :
    3 * 2 * (2 * W + 1) ^ n * n * n.factorial ^ (s + 1) ≤ (W + 2) ^ (4 * K) := by
  have hK : 1 ≤ K := h1.trans hn
  have hKW : K + 1 ≤ W := (Nat.le_self_pow (by omega) _).trans hW
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · obtain rfl : n = 1 := by omega
    obtain rfl : K = 1 := by omega
    simp only [pow_one, Nat.factorial_one, one_pow, mul_one]
    nlinarith [Nat.mul_le_mul hKW hKW]
  have w911673 : 6 * n ≤ (W + 2) ^ 2 := by nlinarith
  have h2 : 2 ^ n ≤ W + 2 :=
    calc 2 ^ n ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ (K + 1) ^ K := Nat.pow_le_pow_left (by omega) _
      _ ≤ W + 2 := by omega
  have hf : n.factorial ≤ W + 2 :=
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (K + 1) ^ K := (Nat.pow_le_pow_left (by omega) n).trans
          (Nat.pow_le_pow_right (by omega) hn)
      _ ≤ W + 2 := by omega
  have hw : (2 * W + 1) ^ n ≤ 2 ^ n * (W + 2) ^ n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) n
  have w596599 : n.factorial ^ (s + 1) ≤ (W + 2) ^ (n + 1) :=
    (Nat.pow_le_pow_left hf _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 3 * 2 * (2 * W + 1) ^ n * n * n.factorial ^ (s + 1)
      = (6 * n) * (2 * W + 1) ^ n * n.factorial ^ (s + 1) := by ring
    _ ≤ (W + 2) ^ 2 * (2 ^ n * (W + 2) ^ n) * (W + 2) ^ (n + 1) := by gcongr
    _ ≤ (W + 2) ^ 2 * ((W + 2) * (W + 2) ^ n) * (W + 2) ^ (n + 1) := by gcongr
    _ = (W + 2) ^ (2 * n + 4) := by ring
    _ ≤ (W + 2) ^ (4 * K) := Nat.pow_le_pow_right (by omega) (by omega)

end w439130.w078010.w973124.w262670
