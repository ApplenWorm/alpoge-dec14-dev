import P.M79515
import P.M39788

namespace w595962

open w242173.K w242173.K.w561525 w123946 MvPolynomial Filter Topology
open private w115807 w057115 from P.M79515

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w874717 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : w529675 (Fin g) N → w529675 (Fin g) N,
    (∀ b, v779970 N Ω 0 (w b) ≠ 0) ∧ ∀ (b : w529675 (Fin g) N × w529675 (Fin g) N), ∃ (u : w529675 (Fin g) 2 → ℂ)
      (t : _ → (w529675 (Fin g) N × w529675 (Fin g) N) × w529675 (Fin g) N × w529675 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (v779970 N Ω (x + y) b.1 * v779970 N Ω 0 (w b.1) * (v779970 N Ω (x - y) b.2 * v779970 N Ω 0 (w b.2))) =
        ∑ d, u d * (v779970 N Ω y (t d).1.1 * v779970 N Ω y (t d).1.2 *
          (v779970 N Ω x (t d).2.1 * v779970 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (v422919 N) fun l l' => by rw [v422919, w240570, smul_add, v422919, v422919]).range
  have mem (b : w529675 (Fin g) N) : v749107 b ∈ S := ⟨up b, (w971033 b).symm⟩
  have w755921 (p : w529675 (Fin g) 2) : (2 : ℝ)⁻¹ • v749107 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, v422919, w586524, w971033, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : w529675 (Fin g) 2) : v749107 p = (2 : ℝ)⁻¹ • v749107 p + (2 : ℝ)⁻¹ • v749107 p := by module
  have two (p : w529675 (Fin g) 2) : v749107 p ∈ S := double p ▸ add_mem (w755921 p) (w755921 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : w529675 (Fin g) N), IsOfFinOrder u ∧
      ∀ a, v159054 1 β (w385834 Ω) a = u * v779970 N Ω a r := hβ.elim fun l e => e ▸ w519711 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : w529675 (Fin g) N => w057115 h (v749107 b)
  choose v w w573381 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : w385834 Ω (v749107 b + v749107 (p b)) = v b * v779970 N Ω 0 (w b) := by simpa [v159054, sym, w287139] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (w573381 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := w115807 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, v749107 b₁ + v749107 b₂ + (v749107 b₁ + v749107 (p b₁)) + (v749107 b₂ + v749107 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (w755921 (p b₁)) (w755921 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : w529675 (Fin g) 2) : β - σ + v749107 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose w188269 r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((w784501 (c d)).mul (w621923 (w221882 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← w791820 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem w098164 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : w529675 (Fin g) N → L} (hx : v760179 i x (v779970 N Ω a)) (hy : v760179 i y (v779970 N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, v760179 j z (v779970 N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := w874717 h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, w573381⟩ := w214666 i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, w568087, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, w568087, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, w366876, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (w971493 h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, w573381, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem w434814 (h : w421579 Ω) : ∃ φ : w529675 (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ v779970 N Ω a = c • fun b => φ b (w443008 Ω a) := by
  choose φ d e using fun b : w529675 (Fin g) N => h.w499379.v159054 h (v749107 b)
  refine ⟨φ, d, fun a => ⟨_, w384488 ((1 : ℝ) * (w040329 a.1 ⬝ᵥ w443008 Ω a)), funext fun b => ?_⟩⟩
  rw [w791820 h, e, Pi.smul_apply, smul_eq_mul]

theorem w570516 {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using v760179.w712243 (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem w124603 (h : w421579 Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ v779970 N Ω a = c • v779970 N Ω (a + w502884 ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (w384488 (sym (w502884 ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.w518426 ((N : ℤ) • l)) (a + v749107 b)
  have s : sym (v749107 b) (w502884 ((N : ℤ) • l)) = sym (w502884 (up b)) (w502884 l) := by
    rw [w971033, w586524, w542873, w370283, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [w791820 h, v159054, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (w385834 _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← w958366, ← w958366, eq_comm, w001669 ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [w668331, w668331, w129431 _ (v749107 b), s, w319795]
  push_cast
  ring

theorem w575151 {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : w421579 Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (w529675 (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (v779970 N Ω (j • a)) Q = 0) (x) : eval (v779970 N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := w434814 (N := N) h
  obtain ⟨P, hP⟩ := h.w867373
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (v779970 N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, w570516 hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have w464246 : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + w502884 ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + w502884 ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [w502884]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (w464246.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := w124603 h N₀ (j • a) (l j)
  rw [hG, ← w570516 hQ c₀, ← k, zero]

end w595962
