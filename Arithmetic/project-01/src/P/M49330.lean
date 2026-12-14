import P.M88224

namespace w595962

open w242173.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}

noncomputable def v748001.w961953 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (w069986 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = w502884 l) (exponent : ∀ l, j (q • w502884 l) = 0) :
    v748001 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  w499241 := h
  ne_zero := q₀
  surjective := w069986
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨w385834 Ω, h.w499379, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • w502884 l = w502884 (16 • l) from (map_nsmul (w089635 g) 16 l).symm]
      refine (h.w518426 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem w737193 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem w119904 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem w458396 (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem w995284 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := v834990.w354140 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem w302028 (k₀ : k ≠ 0) : w019135 g k ≠ 0 := by
  unfold w019135 w100696
  positivity

namespace w051455

theorem w882237 (a : V (Fin g)) : Y.w817967 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.w175774.w039242
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem w075864 {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.w817967 a i = c * Y.w817967 b i := by
  obtain ⟨f, Λ, h⟩ := Y.w175774.w039242
  obtain ⟨P, hP⟩ := Y.cover.w499241.w867373
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem w107686 {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.w817967 a i) = c * Y.w817967 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => w882237 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (w075864.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def w278148 (l : w920138 g k) : V (Fin g) := (16 : ℝ)⁻¹ • v422919 (w019135 g k) (w561525.up l)

theorem w124139.w817967 {e : w807688.w340002 →+* ℂ} {c : w838412 g k m} (h : Y.w124139 e c) (l i) :
    Y.w817967 (w278148 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (w067903 (n := 16) (by decide) _)).trans (h i l)

theorem w165343 (k₀ : k ≠ 0) (hq : q ∣ k) {l : w920138 g k} {x t}
    (h : w561525.up l = x + (16 * k * w019135 g k) • t) :
    Y.cover.map (w278148 l) = Y.cover.map (((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w502884 x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (w019135 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w302028 k₀)
  have e : w278148 l = ((16 * w019135 g (q * r) : ℕ) : ℝ)⁻¹ • w502884 x + r • q • w502884 t := by
    rw [w278148, v422919, h, w561525.w240570, show w502884 (_ • t) = _ • w502884 t from map_nsmul (w089635 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem w137186 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * w019135 g k) • P = 0) :
    ∃ l : w920138 g k, Y.cover.map (w278148 l) = P := by
  have M₀ := w302028 (g := g) k₀
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := w561525.v040221 (m := 16 * k * w019135 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show w561525.up (0 : w920138 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (w165343 k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end w051455

end w595962
