import P.M23767
import P.M78918

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W W.w438850 A Filter Topology

theorem w651308 {τ : Type} (H : MvPolynomial (Option τ) ℂ) (x : τ → ℂ) :
    eval x ((optionEquivLeft ℂ τ H).coeff 0) = eval (fun o : Option τ => o.elim 0 x) H := by
  rw [optionEquivLeft_elim_eval, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
theorem w455697 {τ R S : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {φ : S →ₐ[ℂ] R} {g : Option τ → S}
    {H : MvPolynomial (Option τ) ℂ} (H0 : H ≠ 0) (h : ∀ F, φ (aeval g F) = 0 ↔ H ∣ F) (h0 : φ (g none) ≠ 0) :
    (optionEquivLeft ℂ τ H).coeff 0 ≠ 0 := by
  intro e
  rw [← Polynomial.X_dvd_iff, ← optionEquivLeft_X_none, map_dvd_iff] at e
  obtain ⟨F, rfl⟩ := e
  have h1 := (h F).1 ((mul_eq_zero.1 (by simpa only [map_mul, aeval_X] using (h _).2 dvd_rfl)).resolve_left h0)
  nth_rewrite 2 [← one_mul F] at h1
  simpa using map_dvd (eval 0) ((mul_dvd_mul_iff_right (right_ne_zero_of_mul H0)).1 h1)
theorem both {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {a b : E} (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  by_contra hn
  have l : Differentiable ℂ fun t : ℂ => a + t • (b - a) := by fun_prop
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun t _ => (hf.comp l).analyticAt t)
    (fun t _ => (hg.comp l).analyticAt t) (fun t _ => by_contra fun h => hn ⟨_, mul_ne_zero_iff.1 h⟩) isPreconnected_univ with h | h
  · exact ha (by simpa using h 0 trivial)
  · exact hb (by simpa using h 1 trivial)
theorem w623496 {α : Type} [Finite α] (q : MvPolynomial α ℂ) (q0 : q ≠ 0) : ∃ x : α → ℕ, (∀ i, x i ≤ q.totalDegree) ∧
    eval (fun i => (x i : ℂ)) q ≠ 0 := by
  classical
  by_contra hn
  refine q0 (eq_zero_of_eval_zero_at_prod_finset q (fun _ => (Finset.range (q.totalDegree + 1)).image Nat.cast) (fun i => ?_)
    fun x hx => by_contra fun h => hn ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ _)
  · choose n n1 w570428 using fun i => Finset.mem_image.1 (hx i)
    exact ⟨n, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (n1 i)), by rwa [funext w570428]⟩

def v921748 (f : ℝ → ℝ) : Prop := ∀ᶠ c : ℕ in atTop, ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
theorem v921748.v376620 {f : ℝ → ℝ} (c : ℕ) (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : v921748 f := by
  exact eventually_atTop.2 ⟨c, fun c' hc x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) hc)⟩
theorem v921748.v011996 : v921748 fun x => x := by
  exact v921748.v376620 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem v921748.const (a : ℝ) : v921748 fun _ => a := by
  exact v921748.v376620 ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans (le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem v921748.add {f g : ℝ → ℝ} (hf : v921748 f) (hg : v921748 g) : v921748 fun x => f x + g x := by
  obtain ⟨c, a, b⟩ := (hf.and hg).exists
  refine v921748.v376620 (c + 1) fun x hx => (abs_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [a x hx, b x hx, mul_nonneg hx ((abs_nonneg _).trans (a x hx))]
theorem v921748.mul {f g : ℝ → ℝ} (hf : v921748 f) (hg : v921748 g) : v921748 fun x => f x * g x := by
  obtain ⟨c, a, b⟩ := (hf.and hg).exists
  refine v921748.v376620 (c + c) fun x hx => ?_
  rw [abs_mul, pow_add]
  exact mul_le_mul (a x hx) (b x hx) (abs_nonneg _) ((abs_nonneg _).trans (a x hx))
theorem v921748.pow {f : ℝ → ℝ} (hf : v921748 f) (n : ℕ) : v921748 fun x => f x ^ n := by
  obtain ⟨c, a⟩ := hf.exists
  exact v921748.v376620 (c * n) fun x hx => by rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (a x hx) n
theorem w405995 {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : ∃ c, ∀ e ≤ n, P e c := by
  exact ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e).exists
theorem w938261 {B : ℝ} {x : ℂ} {n : ℕ} (n0 : 0 < n) (w858269 : 0 ≤ B) (h : w134706 B (x ^ n)) : w134706 B x := by
  refine ⟨h.1.of_pow n0, fun σ => ?_⟩
  rcases le_total ‖σ x‖ 1 with a | a
  · exact a.trans (Real.one_le_exp w858269)
  · exact (le_self_pow₀ a n0.ne').trans (by simpa using h.2 σ)
theorem w306053 {A κ : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : v441415 X B k a b) {d : ℂ}
    (hd : w134706 B' d) : v441415 X (B + B') k (fun y => d * a y) b := by
  exact (w703024.w255593 A κ κ X B B' k 1 a b b one_pos h).2.2.2.1 d hd
def w810668 (e : ℕ) (n Y B : ℝ) : ℝ := (n * Y + n + 1) ^ (e + 2) +
  (n + 1) * ((n * Y + n + 1) ^ (e + 2) * ((n * Y + n) * B + (n * Y + n + 1) ^ (e + 2)))
theorem w212632 {A : Type} {X : Set A} {e Δ Q k n n₀ Y : ℕ} {B : ℝ} {a : A → ℂ} {s : A → Fin (e + 1) → ℂ}
    (h : w943200 X (w788783 k) (fun y o => o.elim (a y) (s y)) e Δ Q B) (hB : 0 ≤ B) {H : MvPolynomial (Option (Fin (e + 1))) ℂ}
    (m : w463224 k n H) (hn : n ≤ n₀) (hk : k ≤ Y) (hQ : n₀ * Y ≤ Q) (h0 : ∀ j F, IsWeightedHomogeneous (w788783 k) F j →
      ((∀ y ∈ X, eval (fun o : Option _ => o.elim (a y) (s y)) F = 0) ↔ H ∣ F)) : ∃ d, d ≠ 0 ∧ w134706 (w810668 e n₀ Y B) d ∧
        v441415 X (w810668 e n₀ Y B) k (fun y => d * a y) s ∧ ∀ μ, w134706 (w810668 e n₀ Y B) (d * H.coeff μ) := by
  have e1 : ∀ y, w384715 (fun j i => if j = i then 1 else 0) (s y) = s y := fun y => funext fun j => by simp [w384715]
  obtain ⟨d, d0, d1, d2, G, g1, g2, w731638, w969539⟩ := small h hB (fun j i => if j = i then 1 else 0) n H 0 le_rfl
    (fun j => by simp [apply_ite]) ((Nat.mul_le_mul hn hk).trans hQ) m.pos m.hom m.top.1 m.top.2
    (by simpa only [e1] using (h0 _ H m.hom).2 dvd_rfl) ((n₀ * Y + n₀ + 1) ^ (e + 2)) (by gcongr)
  have w120277 := m.v584265 g1 ((h0 _ G fun μ hμ => m.hom (mem_support_iff.1 (g1 (mem_support_iff.2 hμ)))).1 (by simpa only [e1] using w969539))
  have n1 : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hn
  have w456038 : (k : ℝ) ≤ Y := Nat.cast_le.2 hk
  rw [zero_add] at d1 d2 w731638
  push_cast at d1 d2 w731638
  rw [w810668]
  generalize hρ : ((n₀ : ℝ) * Y + n₀ + 1) ^ (e + 2) = ρ at d1 d2 w731638
  have w575353 : 0 ≤ ρ := by rw [← hρ]; positivity
  have a1 : ρ * ((n * k + n) * B + ρ) ≤ ρ * ((n₀ * Y + n₀) * B + ρ) := by gcongr
  have a2 : n * (ρ * ((n * k + n) * B + ρ)) ≤ n₀ * (ρ * ((n₀ * Y + n₀) * B + ρ)) := by gcongr
  have a3 : 0 ≤ ρ * ((n * k + n) * B + ρ) := by positivity
  have w560602 : 0 ≤ n * (ρ * ((n * k + n) * B + ρ)) := by positivity
  exact ⟨d, d0, w249835.mono d1 (by linarith), w986837 d2 (by linarith), fun μ => w249835.mono
    (by rw [← coeff_C_mul, ← g2, ← w120277]; exact w731638 μ) (by linarith)⟩
theorem v509967 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (𝔞 : Ideal 𝔄) {e k n : ℕ} {H : MvPolynomial (Option (Fin (e + 1))) ℂ}
    (m : w463224 k n H) {a : 𝔄} {s : Fin (e + 1) → 𝔄} (h : aeval (fun o : Option _ => o.elim a s) H = 0) (ha : a ∈ 𝔞)
    (hs : ∀ j : Fin e, s j.succ ∈ 𝔞) (hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (e + 1) → ℂ)) H ≠ 0) {x : 𝔄}
    (hx : x ∈ Ideal.span (Set.range s)) : x ^ (n * k) ∈ 𝔞 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  have h1 := w941637.v563462 (algebraMap ℂ (𝔄 ⧸ 𝔞)) m.hom (Ideal.Quotient.mk 𝔞 (s 0)) fun o =>
    Algebra.ofId ℂ (𝔄 ⧸ 𝔞) (o.elim 0 (Fin.cons 1 0 : Fin (e + 1) → ℂ))
  have h2 := (comp_aeval_apply _ (Ideal.Quotient.mkₐ ℂ 𝔞) H).symm.trans ((congrArg _ h).trans (map_zero _))
  rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (congrArg (fun x => aeval x H) (funext fun o => ?_)).trans h2, eq_comm,
    ((Ne.isUnit (a := aeval _ H) hp).map _).mul_left_eq_zero] at h1
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, Fin.sum_univ_succ, map_add, Ideal.Quotient.eq_zero_iff_mem.2
      (sum_mem fun j _ => 𝔞.mul_mem_left _ (hs j)), add_zero, map_mul, mul_pow, h1, mul_zero]
  · rcases o with _ | j
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    · cases j using Fin.cases <;> simp [Ideal.Quotient.eq_zero_iff_mem.2 (hs _)]

end w581521.w632733.K
