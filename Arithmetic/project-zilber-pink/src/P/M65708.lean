import P.M52904
import P.M14557
import P.M81721
import P.M78096
import P.M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix Complex Filter Topology w581521.w964983.P
open w581521.w964983 (v930430 w731612 v276258 v376252)
open w581521.v783488.w851393 (w206181)
open W (v699051 w409063 w093127)
variable {D : w063846}

theorem w484330 {Γ : Subgroup (w473129 D.n)} {k : ℕ} {f : w295602 D.n ℝ → ℂ} : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y := by
  have : w409063 D (w093127 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.w261683).trans (one_mulVec y)
  simp only [w380327, v974137, this, mul_one, one_mul, forall_const]
  rfl
theorem w608889 (cn : w731612) (a : D.w498032) {ψ : w295602 D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.w366591 fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → v089970 γ y ∈ a.set →
      ‖ψ (v089970 γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, w858269, hB⟩ := w964983.Y.w354482 a cn
  obtain ⟨C₁, C1, h1⟩ := Z.w856118.v042171 a
  obtain ⟨C₂, h2⟩ := Z.w384949.v956908 cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 w570428 y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := w964983.Y.w038680 L.w337615 a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, w964983.Y.w911380 L.w337615 (a.w115587.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.w115587.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.w115587.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) w858269)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul w570428 (pow_le_pow_right₀ (v207317 y) n1) (by positivity) n.cast_nonneg

theorem w978679 (cn : w731612) (w130284 : v783488.w832119) (w012609 : H.w571805) : w558388 := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [w484330] at hf hg ⊢
  obtain ⟨c, -⟩ := w130284 D
  have w092225 := (w042690 cn w130284 L.w229411 D).2.2
  have w109143 : ∀ {γ}, γ ∈ Γ → w323984 D.L D.y₀ γ := fun h => w206181 (lv.1 h)
  have w410163 : ∀ {γ}, w323984 D.L D.y₀ γ → ∀ y ∈ D.X, v276258 D γ (k + k') f y = v276258 D γ k φ y * v276258 D γ k' g y := fun a y hy => by
    rw [v276258, v276258, v276258, e _ (w893910 a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * φ y := fun γ m y hy => (w603047 cn (w109143 m) hy).1
    (w979629 c (w991196 cn c (w109143 m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (w603047 cn (w109143 m) hy).2 (hf.2 γ m y hy), w410163 (w109143 m) y hy, (w603047 cn (w109143 m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have w857491 : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w * u y) → ∀ δ ∈ D.w499190 3, w353565 (v276258 D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [w026549 cn (w206181 (pow_mem m _)) hy, ← v219263 cn (w109143 p) (w206181 d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, w779923, w511153⟩ := w012609 D
  have : Finite (D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := w206181 d
    obtain ⟨S, hS⟩ := w030417 a cn c Y.factorial_pos (w991196 cn c t hφ) ((w092225 _ _ f t).1 hf.1) ((w092225 _ _ g t).1 hg.1) (w857491 φ k l _ d)
      (w857491 f _ hf.2 _ d) (w857491 g _ hg.2 _ d) (w410163 t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (w733844 cn t hx).1)⟩) s b (w779923 a ha)
    exact w608889 cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ →
      v089970 γ y ∈ a.set → ‖v276258 D (q.out⁻¹ : D.w499190 3) k φ (v089970 γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := w215642 (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := w511153 y hy
  obtain ⟨h, w766643⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.w499190 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (w206181 m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.w499190 3) : w473129 D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [w766643, w026549 cn (w206181 m) hy, (w603047 cn (w109143 hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (w206181 m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end w581521.w926680.w682902
