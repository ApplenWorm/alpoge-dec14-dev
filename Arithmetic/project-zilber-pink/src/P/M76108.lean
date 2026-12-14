import P.M03930
import P.M58449
import P.M62955

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Std
open Matrix Complex Filter Topology w581521.w926680
open W (w225675 w093127 w039537 w921278 w739545 w409063 w056596 w997872 w945785 w710748 v699051 w748115 w213904 w467740)
open w964983 (v930430 w731612 w379299)
open L (w656176)

theorem w929911 {D : w063846} {h : w427199 D.n ℝ} (a : N.v298013 D h) (y v : w295602 D.n ℝ) : w770535 D (h *ᵥ y) (h *ᵥ v) = w770535 D y v := by
  rw [w770535, w964983.P.w713683 a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, w770535]
theorem v224196 {D : w063846} {y : w295602 D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ w770535 D y v ∧ w770535 D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, w310890, a⟩ := v783488.w309628.w201113 (Q := D.w569409 y) (w964983.P.v749107 h).2
  obtain ⟨S, S0, b⟩ := v783488.w309628.w747341 (toBilin' (D.w569409 y))
  exact ⟨μ, S, w310890, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem w536605 {D : w063846} {y : w295602 D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : w427199 D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * w770535 D y (A *ᵥ v) ≤ w770535 D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, w310890, S0, a⟩ := v224196 h
  refine ⟨⌈S / μ⌉₊, fun A k w450000 b i j => (le_div_iff₀ w450000).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have w456038 := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) w310890.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at w456038
  refine le_of_eq_of_le ?_ w456038
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem w718507 {D : w063846} {y : w295602 D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → w427199 D.n ℝ) {η : ℝ} (w512593 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : w427199 D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, w770535 D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * w770535 D y v := by
  obtain ⟨μ, S, w310890, S0, a⟩ := v224196 h
  have c : ContinuousAt (fun u : w523590 D.n => (of u)⁻¹) (1 : w427199 D.n ℝ) := continuousAt_matrix_inv (1 : w427199 D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : w523590 D.n in 𝓝 (1 : w427199 D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : w427199 D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos w512593 w310890)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 w512593.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : w063846) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℝ)
structure w263372 (k : ℕ) (Γ : Subgroup (w473129 D.n)) (Ω : Set (w295602 D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → w427199 D.n ℝ)
    (f : ι → w295602 D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ w409063 D (l a), ∃ h ∈ w997872 D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ w997872 D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ w997872 D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * w770535 D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ w770535 D y₀ v
  w442782 : ∀ h ∈ w997872 D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, w770535 D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * w770535 D y₀ v) → ∀ x, (∀ i, x ∈ w409063 D (l (a i))) → w056596 D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ w409063 D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ w056596 D (1 / k) x' x
  grp : ∀ γ ∈ Γ, w656176 ℝ γ ∈ w997872 D ∧ (∀ y ∈ Ω, v089970 γ y ∈ Ω) ∧ ∀ y ∈ D.X, v089970 γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | w056596 D r (v089970 γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * w656176 ℝ γ.1 = w656176 ℝ γ.1 * l a ∧
    ∀ y ∈ w409063 D (l a), f (γ • a) (v089970 γ.1 y) = D.w825404 (v930430 D γ.1) y ^ k * f a y
  w236842 : ∀ a, D.w750543 (f a) ∧ ∀ y ∈ w409063 D (l a), w225675 D k (f a) y ≤ 1
def w612121 : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (w473129 D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), w263372 c η D y₀ t k Γ Ω s l f →
  ∃ u, D.w750543 u ∧ (∀ y ∈ D.X, w225675 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ w409063 D (l a), (∀ x, w056596 D 1 x y → x ∈ Ω) → w225675 D k (u - f a) y ≤ 1 / 2
end

theorem w618362 {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : w427199 n ℝ ≃+* w427199 m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem w933535 {D : w063846} {f j : w295602 D.n ℝ → ℂ} (a : D.w750543 f) (b : D.w750543 j) (k : ℕ) : D.w750543 fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, w747348, w583709⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (w747348.pow k), fun y m => by simp only [a2 y m, w583709 y m]⟩

theorem w098037 (cn : w731612) (tr : w975152) (gp : v508713) (st : w710748) (D₁ : w063846) (t₁ : Fin 2 → w427199 D₁.n ℝ) {η : ℝ} (w512593 : 0 < η)
    (a1 : ∀ i, w379299 D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, w945785 D₁ D g → (∀ i, t i * g = g * t₁ i) → w612121 c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := w536605 (D := D₁) w964983.P.w350410
  obtain ⟨δ, δ0, w930011, w694113⟩ := w718507 w964983.P.w350410 t₁ w512593
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k w484959 Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, w042049⟩ := w618362 r.1 r.2.1
  obtain ⟨T1, w074002, -, w561525, j, w630743, w367541, w030712, w276988⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : w295602 D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => w042049 y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → w427199 D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have w382937 : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ w409063 D (Φ h) ↔ x ∈ w409063 D₁ h := fun h x => and_congr (w382937 x) (by rw [mv, inj])
  have cl : ∀ ρ x y, w056596 D ρ (g *ᵥ x) (g *ᵥ y) ↔ w056596 D₁ ρ x y := fun ρ x y => and_congr (w382937 x) (by
    rw [← mulVec_sub, ← w770535, w074002, w770535])
  have w430843 : ∀ h, Φ h ∈ w997872 D ↔ h ∈ w997872 D₁ := fun h => (w276988 h _ (p1 h)).2.1
  have w271445 : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (w030712 x m).1, z]; simp)
  have w962180 : ∀ (F : w295602 D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → w225675 D k F (g *ᵥ x) = w225675 D₁ k F₁ x := fun F F₁ x m e => by
    rw [w225675, w225675, e, ← (w030712 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have w511031 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (w271445 x m), one_pow, mul_one]
  obtain ⟨φ, w087246, w105579⟩ : ∃ φ : w473129 D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = w656176 ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = v089970 γ (g *ᵥ x) := fun γ x => by rw [← mv, w105579]; rfl
  have w969575 : ∀ γ ∈ Γ, (φ γ).1 ∈ w997872 D₁ := fun γ m => (w430843 _).1 (w105579 γ ▸ (w.grp γ m).1)
  have w403562 : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.w825404 (v930430 D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.w825404 ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := w276988 _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (w969575 γ m)).1) x n
    rwa [w105579] at this
  have w450000 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ w087246).symm.toMonoidHom
  obtain ⟨u, u1, w780697, w991243⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ w409063 D₁ (l a) ∩ w409063 D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, w747348, w583709, w462446⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (w430843 h).1 w747348, (inj _ _).1 ((mv _ _).symm.trans w583709), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h w747348 w583709 i => by
      obtain ⟨a, c1, α, c2, w915672, w905775⟩ := w.den _ ((w430843 h).2 w747348) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h w747348
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((w430843 α).1 c2), e2 _ k w450000 fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := w905775 (g *ᵥ v)
      rw [← map_sub, mv, mv, w074002, w074002] at this
      rw [← w929911 b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((w964983.P.v749107 (b.1.2 _ w964983.P.w350410)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h w747348 w583709 a b s0 s1 n0 n1 x m c => by
      have w462446 := (g1 h w747348).1.1
      have n : ∀ i a, W.w625294 D₁ δ h (t₁ i) (l a) → ∀ v, w770535 D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * w770535 D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, w074002, w074002, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, w929911 w462446]
        exact w694113 u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.w442782 _ ((w430843 h).2 w747348) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le w930011 2)⟩)
      rw [← w042049 x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨w969575 γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((w382937 y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ w087246).surjective γ
      rw [show Γ.equivMapOfInjective φ w087246 γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ w087246 γ).1 = φ γ.1 from rfl]
      obtain ⟨w747348, w583709, w462446⟩ := w.eqv γ a
      refine ⟨w747348, Φ.injective (by rwa [map_mul, map_mul, w105579]), fun y m => ?_⟩
      have z := w271445 y m.1
      have z' := w271445 _ ((g1 _ (w969575 _ γ.2)).1.2 y m.1)
      rw [ac, w462446 _ ((fx _ _).2 m), eq_div_of_mul_eq z (w403562 _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨w933535 ((w561525 _).1 (w.w236842 a).1) w367541.1 k, fun y m => (w962180 _ _ y m.1 (w511031 a y m.1)).ge.trans ((w.w236842 a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (w561525 _).2 (by simpa only [p2] using w933535 u1 w630743.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [w382937] at m
    refine ⟨(w962180 _ u x m (by simp only [p2])).trans_le ((w780697 x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (w780697 x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← w403562 γ n x m]
    ring
  · rw [fx] at m
    exact (w962180 _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← w511031 a x m.1])).trans_le
      (w991243 a x m fun z n => o _ ((cl _ _ _).2 n))

end w581521.w569026.Std
