module

public import P.M79253
public import P.M93813
public import P.M73836
public import P.M38459

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

private noncomputable def w004033 (α : ℕ) (e w : ℂ) (M : ℕ) : ℂ :=
  if α ∣ M then -((α : ℂ) / M) * e * w ^ (M / α) else 0

private theorem w297584 {α : ℕ} (hα : 0 < α) (e w T : ℂ) (k : ℕ) :
    w004033 α e w (α * k) * T ^ (α * k) = -e * ((w * T ^ α) ^ k / k) := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [w004033, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hα, mul_pow, pow_mul,
    Nat.cast_mul, ← div_div, div_self ha]
  ring

private theorem w691301 {α : ℕ} (hα : 0 < α) (e : ℂ) {w T : ℂ} (hy : ‖w * T ^ α‖ < 1) :
    HasSum (fun M => w004033 α e w M * T ^ M) (e * Complex.log (1 - w * T ^ α)) := by
  have hg : Function.Injective fun k : ℕ => α * k := mul_right_injective₀ hα.ne'
  rw [← hg.hasSum_iff]
  · have h := (Complex.hasSum_taylorSeries_neg_log hy).mul_left (-e)
    rw [neg_mul_neg] at h
    exact h.congr_fun fun k => w297584 hα e w T k
  · exact fun M hM => by simp [w004033, show ¬ α ∣ M from fun ⟨k, hk⟩ => hM ⟨k, hk.symm⟩]

private theorem w812323 {ι : Type*} {α : ι → ℕ} (hα : ∀ i, 0 < α i) {e w : ι → ℂ} {T : ℂ}
    (hy : ∀ i, ‖w i * T ^ α i‖ ≤ 1 / 2) (hs : Summable fun i => ‖e i‖ * ‖w i * T ^ α i‖)
    {h : ℕ → ℂ} (hh : ∀ M, HasSum (fun i => w004033 (α i) (e i) (w i) M) (h M)) :
    ∃ S, HasSum (fun i => e i * Complex.log (1 - w i * T ^ α i)) S ∧
      HasSum (fun M => h M * T ^ M) S := by
  let f : ι × ℕ → ℂ := fun x => w004033 (α x.1) (e x.1) (w x.1) x.2 * T ^ x.2
  have hg : Function.Injective fun x : ι × ℕ => (x.1, α x.1 * x.2) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, h2⟩ := hx
    rw [Nat.eq_of_mul_eq_mul_left (hα i) h2]
  have hf : Summable f := by
    rw [← hg.summable_iff]
    · refine Summable.of_norm_bounded (hs.mul_of_nonneg
        ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left 2)
        (fun i => by positivity) (fun k => by positivity)) ?_
      rintro ⟨i, k⟩
      simp only [f, Function.comp_apply, w297584 (hα i), norm_mul (-e i), norm_neg, norm_div,
        norm_pow, Complex.norm_natCast]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rcases k with _ | k
      · simp only [Nat.cast_zero, div_zero]; positivity
      · have h1 : ‖w i * T ^ α i‖ ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hy i) k
        have h2 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        refine (div_le_self (by positivity) h2).trans ?_
        rw [pow_succ', pow_succ, mul_comm 2, mul_assoc, one_div_mul_cancel two_ne_zero, mul_one]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · rintro ⟨i, M⟩ hM
      have : ¬ α i ∣ M := fun ⟨k, hk⟩ => hM ⟨(i, k), by rw [hk]⟩
      simp [f, w004033, this]
  obtain ⟨S, hS⟩ := hf
  have hf' : HasSum (fun x : ℕ × ι => f x.swap) S := (Equiv.prodComm ℕ ι).hasSum_iff.2 hS
  refine ⟨S, HasSum.prod_fiberwise (f := f) hS fun i => ?_,
    HasSum.prod_fiberwise (f := fun x : ℕ × ι => f x.swap) hf' fun M => ?_⟩
  · simpa only [f] using w691301 (hα i) (e i) ((hy i).trans_lt (by norm_num))
  · simpa only [f, Prod.swap_prod_mk] using (hh M).mul_right (T ^ M)

private noncomputable def w101402 (F : v167553 p → w892617 p → ℍ → ℂ) (ψ : v167553 p) (M : ℕ)
    (τ : ℍ) : ℂ :=
  -((p : ℂ) / M) * ∑ x ∈ w828362 M,
    w793129 F ψ ((w387438 M x).map ((↑) : ℤ → ZMod p)) (w882880 (w387438 M x) τ)

private theorem w273198 (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) := by
  simpa using Matrix.map_mul (f := Int.castRingHom (ZMod p)) (L := X) (M := Y)

private theorem w197110 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at this
  simpa using this.symm

private theorem w778826.w754884 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    {G : w892617 p} (hG : G.det = 1) (X : w892617 p) (τ : ℍ) : F (G * ψ) (G * X) τ = F ψ X τ := by
  have w953530 : (G * ψ).w231743 t := hψ.left (by simp [hG])
  obtain ⟨w354342, -, -, -, -, -, -, hiso, -⟩ := H.2.2 ψ hψ
  have hc : ∀ m, c (G * ψ) m (G * X) = c ψ m X := fun m => by
    simpa using hiso ⟨G, hG⟩ 1 m X
  have h1 := ((H.2.2 _ w953530).1 (G * X)).2 τ
  simp only [hc] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique ((w354342 X).2 τ))

private theorem w778826.w428064 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    {G : w892617 p} (hG : G.det = 1) (Y : w892617 p) (τ : ℍ) :
    w793129 F (G * ψ) (G * Y) τ = w793129 F ψ Y τ := by
  have hb : Function.Bijective G.mulVec :=
    (Finite.injective_iff_bijective).1 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det G).2 (hG ▸ isUnit_one)))
  unfold w793129
  congr 1
  rw [← hb.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← H.w754884 hψ hG]
  rw [Matrix.det_fin_two] at hG
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (v 0 * Y 1 1 - v 1 * Y 0 1) * hG

private theorem w778826.w876243 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (g : SL(2, ℤ)) (M : ℕ) (τ : ℍ) :
    w101402 F (g.1.map ((↑) : ℤ → ZMod p) * ψ) M (g • τ) = w101402 F ψ M τ := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [w101402]
  have w233456 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := by
    exact hψ.left (by simp [w197110])
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  unfold w101402
  congr 1
  rw [← w895982 hM (fun Z => w793129 F (g.1.map ((↑) : ℤ → ZMod p) * ψ)
    (Z.map ((↑) : ℤ → ZMod p)) (w882880 Z (g • τ))) ?_ g]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [w527532 (by rwa [w827754 hx]), w273198,
      H.w428064 hψ (w197110 g)]
  · intro Z w512847 γ
    rw [w833357 (by rwa [w512847]), w273198, H.w254042 w233456]

private theorem w119932 {f : ℍ → ℂ} (hf : MDiff f) {M : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ w828362 M) : MDiff fun τ => f (w882880 (w387438 M x) τ) := by
  have hM : M ≠ 0 := (Nat.mem_divisors.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1).2
  have w557112 : 0 < (w387438 M x).det := by
    rw [w827754 hx]; exact_mod_cast Nat.pos_of_ne_zero hM
  have w107972 : ∀ z : ℂ, 0 < z.im → (w882880 (w387438 M x) (ofComplex z) : ℂ) =
      (((M / x.1 : ℕ) : ℂ) * z - x.2) / x.1 := by
    intro z hz
    rw [w707033 w557112, ofComplex_apply_of_im_pos hz]
    simp only [w387438, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_zero, zero_mul,
      sub_zero]
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  refine (hf.comp (f := fun z : ℂ => (((M / x.1 : ℕ) : ℂ) * z - x.2) / x.1) (by fun_prop)
    fun z hz => ?_).congr fun z hz => ?_
  · have h := (w882880 (w387438 M x) (ofComplex z)).im_pos
    rwa [← UpperHalfPlane.coe_im, w107972 z hz] at h
  · simp only [Function.comp_apply, ← w107972 z hz, ofComplex_apply]

private theorem w778826.w000165 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (M : ℕ) :
    MDiff (w101402 F ψ M) := by
  have h : ∀ X, ∀ x ∈ w828362 M, DifferentiableOn ℂ
      ((fun τ => F ψ X (w882880 (w387438 M x) τ)) ∘ ofComplex) {z | 0 < z.im} := fun X x hx =>
    UpperHalfPlane.mdifferentiable_iff.1 (w119932 ((H.2.2 ψ hψ).1 X).1 hx)
  rw [UpperHalfPlane.mdifferentiable_iff]
  unfold w101402 w793129
  refine (DifferentiableOn.fun_sum fun x hx => ?_).const_mul _
  exact (DifferentiableOn.fun_sum fun v _ => (h _ x hx).mul_const _).const_mul _

private def w727916 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (x : ℕ × ZMod p × ℕ) : ℤ :=
  w205162 c ψ (x.1 + 1 : ℕ) x.2.1 ((m₀ : ℤ) - x.2.2)

private noncomputable def w299824 (m₀ : ℕ) (τ : ℍ) (x : ℕ × ZMod p × ℕ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p τ ^ ((x.2.2 : ℤ) - m₀)

private theorem w094376 {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam p τ‖ ≤ δ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨-(p * Real.log δ) / (2 * π), fun τ hτ => ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hτ
  rw [norm_qParam, ← Real.le_log_iff_exp_le hδ, div_le_iff₀ hp, UpperHalfPlane.coe_im]
  linarith

private theorem w778826.w045824 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      (∀ x : ℕ × ZMod p × ℕ, ‖w299824 m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ ≤ 1 / 2) ∧
      Summable fun x : ℕ × ZMod p × ℕ =>
        ‖(w727916 c ψ m₀ x : ℂ)‖ * ‖w299824 m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ := by
  obtain ⟨C, K₀, hc⟩ := H.w138489
  replace hc := hc ψ hψ
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hc 0 0)
  obtain ⟨K, hK, w854993⟩ : ∃ K : ℝ, 0 < K ∧ K₀ ≤ K := ⟨|K₀| + 1, by positivity, by
    linarith [le_abs_self K₀]⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨u, hu⟩ : ∃ u, u = ‖qParam p τ₂‖ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ norm_pos_iff.2 (qParam_ne_zero _)
  have hu1 : u < 1 := hu ▸ norm_qParam_lt_one hp τ₂.im_pos
  obtain ⟨r, hr⟩ : ∃ r, r = -Real.log u / (2 * K) := ⟨_, rfl⟩
  have w463900 : Real.log u < 0 := Real.log_neg hu0 hu1
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) (by positivity)
  have hρ : exp (K * r) * u < 1 := by
    rw [← Real.exp_log hu0, ← Real.exp_add, Real.exp_lt_one_iff, hr]
    have : K * (-Real.log u / (2 * K)) = -Real.log u / 2 := by field_simp
    linarith
  obtain ⟨Y, hY⟩ := w094376 (p := p)
    (δ := min (u ^ m₀ / 2) (exp (-(K / (4 * r))) / 2)) (by positivity)
  refine ⟨Y, fun τ₁ hτ => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖qParam p τ₁‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg _
  obtain ⟨hs1, w344415⟩ := le_min_iff.1 (hs ▸ hY τ₁ hτ)
  have hum : u ^ m₀ ≤ 1 := pow_le_one₀ hu0.le hu1.le
  have hn : ∀ x : ℕ × ZMod p × ℕ, ‖w299824 m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ =
      u ^ x.2.2 / u ^ m₀ * s ^ (x.1 + 1) := by
    intro x
    rw [w299824, norm_mul, norm_mul, norm_zpow, norm_pow, ← hu, ← hs, zpow_sub₀ hu0.ne',
      ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, zpow_natCast, zpow_natCast]
  have hE : exp (K / (4 * r)) * s ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_right_comm, le_div_iff₀ (exp_pos _)] at w344415
    linarith
  refine ⟨fun x => ?_, ?_⟩
  · rw [hn, pow_succ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : u ^ x.2.2 ≤ 1 := pow_le_one₀ hu0.le hu1.le
    have h2 : s ^ x.1 ≤ 1 := pow_le_one₀ hs0 (by linarith)
    calc u ^ x.2.2 * (s * s ^ x.1) ≤ 1 * (s * 1) := by gcongr
      _ ≤ _ := by linarith
  · have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (exp (K * r) * u) ^ y.2 :=
      Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) Summable.of_finite
        (summable_geometric_of_lt_one (by positivity) hρ) (fun _ => zero_le_one)
        (fun _ => by positivity)
    have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
      (summable_nat_add_iff 1).mpr summable_geometric_two
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
      ((g₁.mul_of_nonneg g₃ (fun _ => by positivity) (fun _ => by positivity)).mul_left
        (C / u ^ m₀))
    obtain ⟨i, b, j⟩ := x
    have hsq : √((-(((i + 1 : ℕ) : ℤ) * ((m₀ : ℤ) - j)) : ℤ) : ℝ) ≤
        (i + 1 : ℕ) / (4 * r) + r * j := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      have e : (((i : ℝ) + 1) / (4 * r) + r * j) ^ 2 =
          (((i : ℝ) + 1) / (4 * r) - r * j) ^ 2 + (i + 1) * j := by field_simp; ring
      have : (0 : ℝ) ≤ (i + 1) * m₀ := by positivity
      nlinarith [sq_nonneg (((i : ℝ) + 1) / (4 * r) - r * j)]
    have he : ‖(w727916 c ψ m₀ (i, b, j) : ℂ)‖ ≤
        C * (exp (K / (4 * r)) ^ (i + 1) * exp (K * r) ^ j) := by
      rw [Complex.norm_intCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine (hc _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      calc _ ≤ K * _ := mul_le_mul_of_nonneg_right w854993 (Real.sqrt_nonneg _)
        _ ≤ K * ((i + 1 : ℕ) / (4 * r) + r * j) := mul_le_mul_of_nonneg_left hsq hK.le
        _ = _ := by ring
    rw [hn]
    calc _ ≤ C * (exp (K / (4 * r)) ^ (i + 1) * exp (K * r) ^ j) * (u ^ j / u ^ m₀ * s ^ (i + 1)) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = C / u ^ m₀ * ((exp (K / (4 * r)) * s) ^ (i + 1) * (1 * (exp (K * r) * u) ^ j)) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr

private theorem w178506 {β : Type*} [Fintype β] {G : ℕ × β × ℕ → ℂ} {S : ℂ} (n : ℕ)
    (hG : HasSum G S) (h0 : ∀ i b j, n ≤ i → j < n → G (i, b, j) = 0) :
    S = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b, G (i, b, j) +
      (∑' x : ℕ × β × ℕ, G (x.1, x.2.1, x.2.2 + 1 + n) + ∑' x : ℕ × β, G (x.1, x.2, n)) := by
  have i₁ : Function.Injective fun x : ℕ × β × ℕ => (x.1, x.2.1, x.2.2 + 1 + n) := by
    rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ h; simpa using h
  have i₂ : Function.Injective fun x : ℕ × β => (x.1, x.2, n) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h
  have s₁ : HasSum (fun x => if n < x.2.2 then G x else 0)
      (∑' x : ℕ × β × ℕ, G (x.1, x.2.1, x.2.2 + 1 + n)) := by
    rw [← i₁.hasSum_iff]
    · exact (hG.summable.comp_injective i₁).hasSum.congr_fun fun x => ite_eq_left (by dsimp; omega)
    · rintro ⟨a, b, j⟩ hx
      refine ite_eq_right fun h => hx ⟨(a, b, j - n - 1), ?_⟩
      simp only [Prod.mk.injEq, true_and] at h ⊢
      omega
  have s₂ : HasSum (fun x => if x.2.2 = n then G x else 0) (∑' x : ℕ × β, G (x.1, x.2, n)) := by
    rw [← i₂.hasSum_iff]
    · exact (hG.summable.comp_injective i₂).hasSum.congr_fun fun x => by simp
    · rintro ⟨a, b, j⟩ hx
      exact ite_eq_right fun h => hx ⟨(a, b), by rw [← show j = n from h]⟩
  have s₃ : HasSum (fun x => if x.2.2 < n then G x else 0)
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b, G (i, b, j)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (f := fun x => if x.2.2 < n then G x else 0)
      (s := Finset.range n ×ˢ (Finset.univ ×ˢ Finset.range n)) (by
        rintro ⟨a, b, j⟩ hx
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hx
        simp only [ite_eq_right_iff]
        exact fun hj => h0 a b j (by omega) hj)
    convert h using 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product_right]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.1 hj]
  refine hG.unique ((s₃.add (s₁.add s₂)).congr_fun fun x => ?_)
  rcases lt_trichotomy x.2.2 n with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private theorem w184012 (n : ℕ) (f : ℕ → ℂ) :
    ∏ a ∈ Finset.Icc 1 n, f a = ∏ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 n 1]
  rfl

private theorem w778826.w993414 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    {τ₁ τ₂ : ℍ} {S : ℂ}
    (hy : ∀ x : ℕ × ZMod p × ℕ, ‖w299824 m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ ≤ 1 / 2)
    (hS : HasSum (fun x : ℕ × ZMod p × ℕ => (w727916 c ψ m₀ x : ℂ) *
      Complex.log (1 - w299824 m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1))) S) :
    w025190 c ψ m₀ τ₁ τ₂ = Complex.exp S := by
  obtain ⟨-, -, -, w800715, -⟩ := H.2.2 ψ hψ
  have hq : qParam p τ₂ ≠ 0 := qParam_ne_zero _
  rw [w178506 m₀ hS fun i b j hi hj => by
    have h1 : (1 : ℤ) ≤ (m₀ : ℤ) - j := by omega
    have h2 : (m₀ : ℤ) + 1 ≤ (i + 1 : ℕ) := by omega
    rw [w727916, w205162, w800715 _ _ (by nlinarith), Int.cast_zero, zero_mul], Complex.exp_add,
    w025190]
  congr 1
  · have hβ : qParam p τ₂ ^ (-w070543 1 c ψ m₀) = ∏ a ∈ Finset.Icc 1 m₀,
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
          (qParam p τ₂ ^ (-(d : ℤ))) ^ w205162 c ψ a b d := by
      simp only [qParam, ← Complex.exp_int_mul, ← Complex.exp_sum, w070543]
      simp [Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [hβ, w603106, ← Finset.prod_mul_distrib, w184012, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib, w184012, Complex.exp_sum, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← Finset.prod_mul_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hd : ((m₀ - 1 - j + 1 : ℕ) : ℤ) = (m₀ : ℤ) - j := by
      rw [Finset.mem_range] at hj; omega
    have w713276 : 1 - w299824 m₀ τ₂ (i, b, j) * qParam p τ₁ ^ (i + 1) ≠ 0 :=
      fun h => absurd (sub_eq_zero.1 h ▸ hy (i, b, j)) (by norm_num)
    rw [Complex.exp_int_mul, Complex.exp_log w713276, ← mul_zpow, ← zpow_natCast (qParam p τ₂), hd,
      mul_sub, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, neg_sub, w727916, w299824]
    congr 2; ring
  · congr 2
    · refine tsum_congr fun x => ?_
      have e₁ : (m₀ : ℤ) - (x.2.2 + 1 + m₀ : ℕ) = -((x.2.2 + 1 : ℕ) : ℤ) := by push_cast; ring
      have e₂ : ((x.2.2 + 1 + m₀ : ℕ) : ℤ) - m₀ = (x.2.2 + 1 : ℕ) := by push_cast; ring
      simp only [w727916, w299824, e₁, e₂, zpow_natCast]
      rw [mul_right_comm]
    · exact tsum_congr fun x => by simp [w727916, w299824, w205162]

private theorem w778826.w684401 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (X : w892617 p) (τ : ℍ) :
    HasSum (fun m : ℤ => (c ψ m X : ℂ) * qParam p τ ^ m) (F ψ X τ) := by
  obtain ⟨w354342, -, -, w800715, -⟩ := H.2.2 ψ hψ
  have hq : qParam p τ ≠ 0 := qParam_ne_zero _
  have h1 := ((w354342 X).2 τ).mul_left (qParam p τ ^ (-(m₀ : ℤ)))
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul] at h1
  have hg : Function.Injective (fun n : ℕ => (n : ℤ) - m₀) := fun a b h => by simpa using h
  refine (hg.hasSum_iff fun m hm => ?_).1 (h1.congr_fun fun n => ?_)
  · rw [w800715 m X (by by_contra h; exact hm ⟨(m + m₀).toNat, by simp; omega⟩), Int.cast_zero,
      zero_mul]
  · rw [Function.comp_apply, zpow_sub₀ hq, zpow_natCast, _root_.zpow_neg, zpow_natCast]
    ring

private theorem w818563 {a : ℕ} (ha : 0 < a) (s : ℤ) :
    ∑ b ∈ Finset.range a, Complex.exp (-(2 * π * Complex.I * b * s / a)) =
      if (a : ℤ) ∣ s then (a : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp a ha.ne'
  have w462571 : ∀ b : ℕ, Complex.exp (-(2 * π * Complex.I * b * s / a)) =
      (Complex.exp (2 * π * Complex.I / a) ^ (-s)) ^ b := fun b => by
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [w462571, ← Int.dvd_neg (b := s), ← hζ.zpow_eq_one_iff_dvd]
  split_ifs with hd
  · simp [hd]
  · rw [geom_sum_eq hd, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (-s), _root_.zpow_mul,
      zpow_natCast, hζ.pow_eq_one, _root_.one_zpow, sub_self, zero_div]

private theorem w778826.w861906 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    {a : ℕ} (ha : 0 < a) (v₀ v₁ : ZMod p) {m : ℤ} (hc : c ψ m !![(a : ZMod p), v₀; 0, v₁] ≠ 0) :
    ∃ s : ℤ, m + a * (v₁.val : ℤ) = p * s ∧
      ((a : ℤ) ∣ s ↔ (a : ℤ) ∣ m ∧ v₁ = ((-(m / a) : ℤ) : ZMod p)) := by
  obtain ⟨-, -, -, -, hcong, -⟩ := H.2.2 ψ hψ
  have hm : (m : ZMod p) = -((a : ZMod p) * v₁) := by
    by_contra h
    exact hc (hcong m _ (by simpa [Matrix.det_fin_two_of] using h))
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have h0 : ((m + a * (v₁.val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hm, ZMod.natCast_zmod_val]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
  refine ⟨s, hs, ⟨fun ⟨k, hk⟩ => ?_, fun ⟨⟨n, hn⟩, w573381⟩ => ?_⟩⟩
  · have w062960 : m = a * (p * k - v₁.val) := by rw [hk] at hs; linear_combination hs
    exact ⟨⟨_, w062960⟩, by rw [w062960, Int.mul_ediv_cancel_left _ ha0]; simp⟩
  · rw [hn, Int.mul_ediv_cancel_left _ ha0] at w573381
    have h1 : ((n + (v₁.val : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, w573381]; push_cast; ring
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
    exact ⟨k, mul_left_cancel₀ hp0 (by rw [← hs, hn]; linear_combination (a : ℤ) * hk)⟩

private theorem w876569 {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (v₀ v₁ : ZMod p)
    {m s : ℤ} (hs : m + a * (v₁.val : ℤ) = p * s) (τ : ℍ) :
    ∑ b ∈ Finset.range a, qParam p (w882880 (w387438 (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      ZMod.stdAddChar v₀ ^ d * Complex.exp (2 * π * Complex.I * m * d * τ / (a * p)) *
        if (a : ℤ) ∣ s then (a : ℂ) else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [← w818563 ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have w841431 : w387438 (a * d) (a, b) = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
    rw [w387438, Nat.mul_div_cancel_left _ ha]
  have w557112 : 0 < (w387438 (a * d) (a, b)).det := by
    rw [w841431, Matrix.det_fin_two_of, mul_zero, sub_zero]; positivity
  have w573381 : -(v₁ * (b : ZMod p)) = ((-(v₁.val * b) : ℤ) : ZMod p) := by simp
  have hm : (m : ℂ) = p * s - a * v₁.val :=
    eq_sub_of_add_eq (by exact_mod_cast hs)
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm v₀, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    w573381, ZMod.stdAddChar_coe, w707033 w557112, w841431, qParam, ← Complex.exp_int_mul, mul_left_comm,
    mul_assoc (ZMod.stdAddChar v₀ ^ d), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  rw [hm, zero_mul, sub_zero]
  field_simp
  ring

private theorem w778826.w409656 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (v₀ : ZMod p) (τ : ℍ) (m : ℤ) :
    ∑ b ∈ Finset.range a, ∑ v₁ : ZMod p, (c ψ m !![(a : ZMod p), v₀; 0, v₁] : ℂ) *
        qParam p (w882880 (w387438 (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      if (a : ℤ) ∣ m then (a : ℂ) * c ψ m (w805648 a v₀ (-(m / a))) *
        (ZMod.stdAddChar v₀ * qParam p τ ^ (m / a)) ^ d else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have key : ∀ v₁ : ZMod p, ∑ b ∈ Finset.range a, (c ψ m !![(a : ZMod p), v₀; 0, v₁] : ℂ) *
        qParam p (w882880 (w387438 (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      if v₁ = ((-(m / a) : ℤ) : ZMod p) then if (a : ℤ) ∣ m then
        (a : ℂ) * c ψ m !![(a : ZMod p), v₀; 0, v₁] *
          (ZMod.stdAddChar v₀ * qParam p τ ^ (m / a)) ^ d else 0 else 0 := by
    intro v₁
    by_cases hc : c ψ m !![(a : ZMod p), v₀; 0, v₁] = 0
    · simp [hc]
    obtain ⟨s, hs, hiff⟩ := H.w861906 hψ ha v₀ v₁ hc
    simp_rw [mul_assoc (c ψ m _ : ℂ)]
    rw [← Finset.mul_sum, w876569 ha hd v₀ v₁ hs, ← ite_and]
    by_cases h : (a : ℤ) ∣ s
    · obtain ⟨⟨n, rfl⟩, w573381⟩ := hiff.1 h
      rw [ite_eq_left h, ite_eq_left ⟨w573381, dvd_mul_right _ _⟩, mul_pow,
        Int.mul_ediv_cancel_left _ (by exact_mod_cast ha.ne'), qParam, ← Complex.exp_int_mul,
        ← Complex.exp_nat_mul]
      rw [show (d : ℂ) * (n * (2 * π * Complex.I * τ / (p : ℝ))) =
        2 * π * Complex.I * ((a * n : ℤ) : ℂ) * d * τ / (a * p) by push_cast; field_simp]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h'.symm), mul_zero, mul_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun v₁ _ => key v₁, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), w805648, Int.cast_natCast]

private theorem w778826.w898700 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (i : ℕ) {d : ℕ} (hd : 0 < d) (v₀ : ZMod p) (τ : ℍ) :
    HasSum (fun j : ℕ => ((i + 1 : ℕ) : ℂ) * w727916 c ψ m₀ (i, v₀, j) * w299824 m₀ τ (i, v₀, j) ^ d)
      (∑ b ∈ Finset.range (i + 1), ∑ v₁ : ZMod p, F ψ !![((i + 1 : ℕ) : ZMod p), v₀; 0, v₁]
        (w882880 (w387438 ((i + 1) * d) (i + 1, b)) τ) *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p))) := by
  have ha : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have h := hasSum_sum (s := Finset.range (i + 1)) fun b _ =>
    hasSum_sum (s := Finset.univ) fun (v₁ : ZMod p) _ =>
      (H.w684401 hψ !![((i + 1 : ℕ) : ZMod p), v₀; 0, v₁]
        (w882880 (w387438 ((i + 1) * d) (i + 1, b)) τ)).mul_right
        (ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)))
  simp only [H.w409656 hψ i.succ_pos hd] at h
  have hg : Function.Injective fun j : ℕ => ((i + 1 : ℕ) : ℤ) * ((j : ℤ) - m₀) := fun j k hjk => by
    simpa using mul_left_cancel₀ ha hjk
  rw [← hg.hasSum_iff] at h
  · refine h.congr_fun fun j => ?_
    simp only [Function.comp_apply, w727916, w299824, w205162]
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ ha, ← mul_neg, neg_sub,
      neg_sub]
  · intro m hm
    refine ite_eq_right_iff.2 fun ⟨n, hn⟩ => ?_
    have h1 : n < -(m₀ : ℤ) := by
      by_contra h1; exact hm ⟨(n + m₀).toNat, by simp only [hn]; congr 1; omega⟩
    rw [(H.2.2 ψ hψ).2.2.2.1 m _ (by rw [hn]; push_cast; nlinarith), Int.cast_zero, mul_zero,
      zero_mul]

private theorem w778826.w618641 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (τ : ℍ) (M : ℕ) :
    HasSum (fun x : ℕ × ZMod p × ℕ => w004033 (x.1 + 1) (w727916 c ψ m₀ x) (w299824 m₀ τ x) M)
      (w101402 F ψ M τ) := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [w004033, w101402]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let R : ℕ → ZMod p → ℂ := fun a v₀ => ∑ b ∈ Finset.range a, ∑ v₁ : ZMod p,
    F ψ !![(a : ZMod p), v₀; 0, v₁] (w882880 (w387438 M (a, b)) τ) *
      ZMod.stdAddChar (v₀ * ((M / a : ℕ) : ZMod p) - v₁ * (b : ZMod p))
  have hR : w101402 F ψ M τ = ∑ a ∈ M.divisors, ∑ v₀, -(M : ℂ)⁻¹ * R a v₀ := by
    rw [w101402, w828362, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hf : (Finset.range M).filter (· < a) = Finset.range a := by
      have := Nat.divisor_le ha
      ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hf, ← Finset.mul_sum, Finset.sum_comm]
    simp only [w793129]
    rw [← Finset.mul_sum, ← mul_assoc, show -((p : ℂ) / M) * (p : ℂ)⁻¹ = -(M : ℂ)⁻¹ by field_simp]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [w387438, finTwoArrowEquiv_symm_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast, Int.cast_zero]
  rw [hR]
  refine (hasSum_sum fun a ha => hasSum_sum fun v₀ _ => (?_ : HasSum (fun x : ℕ × ZMod p × ℕ =>
    if a = x.1 + 1 then if v₀ = x.2.1 then
      w004033 (x.1 + 1) (w727916 c ψ m₀ x) (w299824 m₀ τ x) M else 0 else 0) _)).congr_fun
    fun x => ?_
  · obtain ⟨d, rfl⟩ := Nat.dvd_of_mem_divisors ha
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_mem_divisors ha).ne'
    have hg : Function.Injective fun j : ℕ => (i, v₀, j) := fun j k h => by simpa using h
    rw [← hg.hasSum_iff]
    · have h := (H.w898700 hψ i (Nat.pos_of_mul_pos_left hM) v₀ τ).mul_left
        (-(((i + 1) * d : ℕ) : ℂ)⁻¹)
      simp only [R, Nat.mul_div_cancel_left _ i.succ_pos]
      refine h.congr_fun fun j => ?_
      simp only [Function.comp_apply, ite_true, w004033, dvd_mul_right,
        Nat.mul_div_cancel_left _ i.succ_pos]
      ring
    · rintro ⟨i', b, j⟩ hx
      simp only [ite_eq_right_iff, add_left_inj]
      rintro rfl rfl
      exact absurd ⟨j, rfl⟩ hx
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Nat.mem_divisors]
    by_cases h : x.1 + 1 ∣ M <;> simp [h, hM.ne', w004033]

theorem w778826.w439961 (H : w778826 t N₀ m₀ c F) :
    ∃ h : v167553 p → ℕ → ℍ → ℂ, (∀ ψ M, MDiff (h ψ M)) ∧
      (∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)) M τ,
        h (g.1.map ((↑) : ℤ → ZMod p) * ψ) M (g • τ) = h ψ M τ) ∧
      ∀ ψ : v167553 p, ψ.w231743 t → ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
        Summable (fun M => h ψ M τ₂ * qParam p τ₁ ^ M) ∧
          w025190 c ψ m₀ τ₁ τ₂ = Complex.exp (∑' M, h ψ M τ₂ * qParam p τ₁ ^ M) := by
  classical
  refine ⟨fun ψ M => if ψ.w231743 t then w101402 F ψ M else 0, fun ψ M => ?_,
    fun ψ hψ g M τ => ?_, fun ψ hψ τ₂ => ?_⟩
  · dsimp only
    split_ifs with hψ
    · exact H.w000165 hψ M
    · exact mdifferentiable_const
  · simp only [hψ.left (ne_of_eq_of_ne (w197110 g) one_ne_zero), hψ, ite_true, H.w876243 hψ]
  · obtain ⟨Y, hY⟩ := H.w045824 hψ τ₂
    refine ⟨Y, fun τ₁ hτ => ?_⟩
    obtain ⟨hy, hs⟩ := hY τ₁ hτ
    obtain ⟨S, h₁, h₂⟩ := w812323 (fun x : ℕ × ZMod p × ℕ => x.1.succ_pos) hy hs
      (H.w618641 hψ τ₂)
    simp only [hψ, ite_true]
    exact ⟨h₂.summable, by rw [h₂.tsum_eq, H.w993414 hψ hy h₁]⟩

end w461327.E
