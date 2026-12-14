import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w093736
open MvPolynomial Matrix
section
variable {K ι : Type} {g : ℕ} [Field K] [Fintype ι] (e : K →+* ℂ) (ϑ : (Fin g → ℂ) → ι → ℂ)
def v413950 (U : Submodule ℂ (Fin g → ℂ)) : Ideal (MvPolynomial ι K) := ⨅ z : U × ℂ, RingHom.ker (eval₂Hom e (z.2 • ϑ z.1))
variable {e ϑ}
omit [Fintype ι] in
theorem w258379 {U : Submodule ℂ (Fin g → ℂ)} {p : MvPolynomial ι K} : p ∈ v413950 e ϑ U ↔ ∀ v ∈ U, ∀ c : ℂ, eval₂ e (c • ϑ v) p = 0 :=
  (Submodule.mem_iInf _).trans ⟨fun h v w573381 c => h (⟨v, w573381⟩, c), fun h z => h z.1 z.1.2 z.2⟩
theorem w382937 (F : Set (Submodule ℂ (Fin g → ℂ))) (h : F.Nonempty) : ∃ U ∈ F, ∀ U' ∈ F, v413950 e ϑ U ≤ v413950 e ϑ U' → v413950 e ϑ U' ≤ v413950 e ϑ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, m⟩ := (wellFounded_gt (α := Ideal (MvPolynomial ι K))).has_min (v413950 e ϑ '' F) (h.image _)
  exact ⟨U, hU, fun U' h' l => (l.eq_or_lt.resolve_right (m _ ⟨U', h', rfl⟩)).ge⟩
theorem w301269 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ι → ℂ} (h : Differentiable ℂ f) (p : MvPolynomial ι K) : Differentiable ℂ fun t => eval₂ e (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (differentiable_pi.1 h i)
theorem v113605 (h : Differentiable ℂ ϑ) {U : Submodule ℂ (Fin g → ℂ)} {p q : MvPolynomial ι K} (m : p * q ∈ v413950 e ϑ U) : p ∈ v413950 e ϑ U ∨ q ∈ v413950 e ϑ U := by
  simp only [w258379] at m ⊢
  by_contra! c
  obtain ⟨⟨v, w573381, a, ha⟩, w, hw, b, hb⟩ := c
  have d : Differentiable ℂ fun t : ℂ => (a + t * (b - a)) • ϑ (v + t • (w - v)) := Differentiable.fun_smul (by fun_prop) (h.comp (by fun_prop))
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) ((w301269 (e := e) d p).differentiableOn.analyticOnNhd isOpen_univ)
    ((w301269 (e := e) d q).differentiableOn.analyticOnNhd isOpen_univ) (fun t _ => (eval₂_mul _ _).symm.trans (m _ (U.add_mem w573381 (U.smul_mem t (U.sub_mem hw w573381))) _))
    isPreconnected_univ with z | z
  · exact ha (by simpa using z 0 trivial)
  · exact hb (by simpa using z 1 trivial)
theorem v434556 (h : Differentiable ℂ ϑ) {U : Submodule ℂ (Fin g → ℂ)} {Λ : AddSubgroup (Fin g → ℂ)} (hU : ∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) {p : MvPolynomial ι K}
    (hp : ∀ v ∈ U, ∀ n : ℕ, n ≠ 0 → n • v ∈ Λ → ∀ c : ℂ, eval₂ e (c • ϑ v) p = 0) : p ∈ v413950 e ϑ U := by
  let D : AddSubmonoid (Fin g → ℂ) := ⟨⟨{v | v ∈ U ∧ ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Λ}, by
    rintro a b ⟨ha, n, n0, hn⟩ ⟨hb, m, m0, hm⟩
    refine ⟨U.add_mem ha hb, n * m, mul_ne_zero n0 m0, ?_⟩
    rw [smul_add, mul_nsmul, mul_nsmul']
    exact Λ.add_mem (Λ.nsmul_mem hn m) (Λ.nsmul_mem hm n)⟩, U.zero_mem, 1, one_ne_zero, by simp⟩
  have key : ∀ v ∈ Submodule.span ℝ (U ∩ Λ : Set (Fin g → ℂ)), ∀ r : ℝ, r • v ∈ D.topologicalClosure := fun v w573381 => by
    induction w573381 using Submodule.span_induction with
    | mem v w573381 =>
      refine fun r => Rat.denseRange_cast.induction_on (p := fun r : ℝ => r • v ∈ D.topologicalClosure) r
        (D.isClosed_topologicalClosure.preimage (f := fun r : ℝ => r • v) (by fun_prop)) fun q => D.le_topologicalClosure ⟨U.smul_of_tower_mem _ w573381.1, q.den, q.den_ne_zero, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact Λ.zsmul_mem w573381.2 _
    | zero => exact fun r => by rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => exact fun r => by rw [smul_add]; exact add_mem (ha r) (hb r)
    | smul s a _ ha => exact fun r => by rw [smul_smul]; exact ha _
  refine w258379.2 fun v w573381 c => ?_
  have := key v (hU v w573381) 1
  rw [one_smul] at this
  exact closure_minimal (s := (D : Set (Fin g → ℂ))) (t := {v | eval₂ e (c • ϑ v) p = 0}) (fun w h => by
      obtain ⟨hw, n, n0, hn⟩ : w ∈ U ∧ ∃ n : ℕ, n ≠ 0 ∧ n • w ∈ Λ := h
      exact hp w hw n n0 hn c)
    (isClosed_eq (w301269 (h.const_smul c) p).continuous continuous_const) this
omit [Fintype ι] in
theorem w206100 {L : Type} [Field L] (j : K →+* L) (c : L) (y : ι → K) (p : MvPolynomial ι K) :
    eval₂ j (c • (j ∘ y)) p = (aeval (fun i => Polynomial.C (y i) * Polynomial.X) p).eval₂ j c := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [hp, Polynomial.eval₂_mul, mul_comm c]
omit [Fintype ι] in
theorem v325187 (p : MvPolynomial ι K) (d : ℕ) : (fun y : ι → K => (aeval (fun i => Polynomial.C (y i) * Polynomial.X) p).coeff d) ∈
    Submodule.span K (Set.range fun (w : Fin d → ι) (y : ι → K) => ∏ j, y (w j)) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    cases d with
    | zero => convert Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (f := fun (w : Fin 0 → ι) (y : ι → K) => ∏ j, y (w j)) Fin.elim0)) using 1; ext y; simp
    | succ d => convert Submodule.zero_mem _ using 1; ext y; simp [Polynomial.coeff_C]
  | add p q hp hq => convert Submodule.add_mem _ (hp d) (hq d) using 1; ext y; simp
  | mul_X p i hp =>
    cases d with
    | zero => convert Submodule.zero_mem _ using 1; ext y; simp
    | succ d =>
      have : ∀ f ∈ Submodule.span K (Set.range fun (w : Fin d → ι) (y : ι → K) => ∏ j, y (w j)),
          (fun y => f y * y i) ∈ Submodule.span K (Set.range fun (w : Fin (d + 1) → ι) (y : ι → K) => ∏ j, y (w j)) := fun f hf => by
        induction hf using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨w, rfl⟩ := hf
          exact Submodule.subset_span ⟨Fin.cons i w, by ext y; simp [Fin.prod_univ_succ, mul_comm]⟩
        | zero => convert Submodule.zero_mem _ using 1; ext y; simp
        | add a b _ _ ha hb => convert Submodule.add_mem _ ha hb using 1; ext y; simp [add_mul]
        | smul s a _ ha => convert Submodule.smul_mem _ s ha using 1; ext y; simp [mul_assoc]
      convert this _ (hp d) using 1
      ext y
      rw [map_mul, aeval_X, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
theorem w884758 [Infinite K] {T : Type} (x : T → ι → K) (S : Set T) (y : ι → K) (h : ∀ d (q : (Fin d → ι) → K), (∀ a ∈ S, q ⬝ᵥ (fun w => ∏ j, x a (w j)) = 0) → q ⬝ᵥ (fun w => ∏ j, y (w j)) = 0)
    {p : MvPolynomial ι K} (hp : ∀ a ∈ S, ∀ c : K, eval (c • x a) p = 0) (c : ℂ) : eval₂ e (c • (e ∘ y)) p = 0 := by
  have : aeval (fun i => Polynomial.C (y i) * Polynomial.X) p = 0 := Polynomial.ext fun d => by
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (v325187 p d)
    have e1 : ∀ y : ι → K, q ⬝ᵥ (fun w => ∏ j, y (w j)) = (aeval (fun i => Polynomial.C (y i) * Polynomial.X) p).coeff d := fun y => by
      simpa [dotProduct] using congrFun hq y
    rw [← e1]
    refine h d q fun a ha => ?_
    rw [e1, Polynomial.funext (q := 0) fun c => (w206100 (RingHom.id K) c (x a) p).symm.trans ((hp a ha c).trans Polynomial.eval_zero.symm), Polynomial.coeff_zero]
  rw [w206100, this, Polynomial.eval₂_zero]
omit [Fintype ι] in
theorem v037707 {η : ι → ℂ} {y : ι → K} {c₀ : ℂ} (h : η = c₀ • (e ∘ y)) (h0 : η ≠ 0) {p : MvPolynomial ι K} (hp : ∀ c : ℂ, eval₂ e (c • η) p = 0) (c : K) : eval (c • y) p = 0 := by
  have c0 : c₀ ≠ 0 := by rintro rfl; exact h0 (h.trans (zero_smul _ _))
  have a := hp (e c * c₀⁻¹)
  rw [h, smul_smul, inv_mul_cancel_right₀ c0] at a
  have b := eval₂_comp_left e (RingHom.id K) (c • y) p
  rw [RingHom.comp_id, show e ∘ (c • y) = e c • (e ∘ y) from _root_.funext fun i => map_mul e c (y i), a] at b
  exact (map_eq_zero e).1 b
end

theorem v121985 {T : Type} [AddCommGroup T] {S : Set T} {a : T} {B : ℕ} (h : ∀ j : ℕ, j • a ∈ S) (hB : S.encard ≤ B) : addOrderOf a ≤ B := by
  have := (Set.encard_le_encard_of_injOn (fun j _ => h j) (nsmul_injOn_Iio_addOrderOf (x := a))).trans hB
  rw [← Finset.coe_Iio, Set.encard_coe_eq_coe_finsetCard, Nat.card_Iio] at this
  exact_mod_cast this

theorem v952775 {d k t o n α α' β γ : ℕ} (d0 : 0 < d) (hk : k ≤ t * d) (ho : o ≤ (2 * k) ^ α) (hn : n ≤ (2 * k) ^ β) (hα : α ≤ α') (h : 9 * (1 + t) * (α' + β) ≤ γ) : o * n ≤ (2 * d) ^ γ := by
  have a : 2 * k ≤ (2 * d) ^ (1 + t) := by
    have := Nat.mul_le_mul_left (2 * d) ((Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * d) t))
    rw [pow_add, pow_one]
    nlinarith
  refine (Nat.mul_le_mul ho hn).trans ?_
  rw [← pow_add]
  refine (Nat.pow_le_pow_left a _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (le_trans (Nat.mul_le_mul (by omega) (by omega)) h)

theorem w042391 (g x : ℕ) (h : x = g + 16) : 2 * (8 * g) ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have x0 : x ≠ 0 := by omega
  have a : 2 ≤ x ^ x ^ x ^ x := le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ x0) x)
  refine le_trans ?_ ((Nat.pow_le_pow_right (Nat.pos_of_ne_zero x0) a).trans (Nat.self_le_factorial _))
  subst h
  nlinarith
end w249175.P.w093736
