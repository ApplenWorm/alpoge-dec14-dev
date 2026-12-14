import P.M82685

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.T
open w901613.K
open E291425 (w687479)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (v954643 K N)}

variable [NumberField K] {σ : K →+* w687479} {U V : ℝ}
theorem w086519 {f : v838904 K N e} (e1 : 1 ≤ e) (h : f.v006515 X Y) (g : v893965 (2 * (w901613.X.w841755 N e + e)) X) (a : w135607 U X)
    (b : w135607 U Y) {z : v954643 w687479 N} (z0 : z ≠ 0) : e * v156560 z ≤ v156560 ((f.map σ).v089970 z) + w220534 N (w901613.X.w841755 N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := w026814 σ z
  rw [show (f.map (j.comp s)).v089970 (j ∘ z) = j ∘ (f.map s).v089970 z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (w011741 _ _ _), w901613.X.w787510, w901613.X.w787510]
  exact w268343 (fun i => by
      obtain ⟨A, -, w⟩ := w901613.X.w626225 (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((w611470 s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem w623790 (C : w478944 σ m) {X : Set (v954643 K 1)} (w902116 : v893965 (2 * m) X) (a : w135607 V X) (g : GL (Fin 3) w687479) (w647341 : 0 ≤ U)
    (b : ∀ t ∈ X, v156560 (g.1 *ᵥ C.v749107 (σ ∘ t)) ≤ U) : ∃ (c : w529675 m → w687479) (r : w687479), r ≠ 0 ∧
      (∀ t, (fun i => eval t (w727134 c i)) = r • g.1 *ᵥ C.v749107 t) ∧
      v156560 c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := w026814 σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => w608470 (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (w727134 (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.v749107 t) i := fun t i => by
    rw [← w469324, show w727134 (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : w529675 m → L) (t : v954643 K 1) i, eval (j.comp s ∘ t) (w727134 (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (w544947 L 1 m μ)) := fun c t i => by
    rw [← w469324]; exact (w011741 j _ (s ∘ t)).trans (by simp [w727134, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.v749107 t ≠ 0 := fun t h => v838904.w760741 g _ ▸ (v838904.v957874 g).w928304 fun z =>
    h (C.w458269 t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => v054026 (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (w544947 L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (w544947 L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.v479103 w902116; positivity)
    (fun p => (w802978 _ _ _ _).trans (add_le_add ((w901613.X.w787510 j _).symm.trans_le ((congrArg v156560 (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((w615534 _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (w544947 L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← w469324, show w727134 (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (w389724 _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((v838904.v957874 g⁻¹).hom i).aeval _ (w258290 (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (w727134 (j ∘ v)) ((v838904.v957874 g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (w727134 (j ∘ v) i)) i :=
    fun t i => (w979088 _ _ _).trans (congrFun (v838904.w760741 _ _) i)
  obtain ⟨r, hr⟩ := w376713 C u fun i l => sub_eq_zero.1 (w023851.1 ((w611470 (j.comp s)).2 w902116) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (v838904.w760741 g _ ▸ (v838904.v957874 g).w928304 (w658998 C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (w727134 (j ∘ v) i)) = (eval (j.comp s ∘ t) (w727134 (j ∘ v) n) /
          (g.1 *ᵥ C.v749107 (j.comp s ∘ t)) n) • g.1 *ᵥ C.v749107 (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((w389724 _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, w478944.v749107]
      ring))
  have k : ∀ t, (fun i => eval t (w727134 (j ∘ v) i)) = r • g.1 *ᵥ C.v749107 t := fun t => by
    rw [← mulVec_smul, show r • C.v749107 t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((w469324 j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (w901613.X.w787510 j v).trans_le ?_⟩
  simpa [w168457] using v3
omit [NumberField K] in
theorem w563627 {m' : ℕ} (C : w478944 σ m) (C' : w478944 σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem w179702 {δ b D n J : ℕ} {f : w201436 K δ} (C : w572913 f σ b D n J) {j : ℕ} (h : j < J) (t : v954643 w687479 1) :
    ∃ c : w687479, (C.C (j + 1)).v749107 (((C.φ j).map σ).v089970 t) = c • f.up σ ((C.C j).v749107 t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end w901613.T
