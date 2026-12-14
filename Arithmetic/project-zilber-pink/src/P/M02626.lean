import P.M88368
import P.M85686
set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace w581521.w243304.w101995
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : w529675 m} {τ : w213904 T}

theorem w157881 {σ : Type} (τ : T.R →ₐ[w340002] MvPowerSeries σ ℂ) (a : w340002) : τ (algebraMap w340002 T.R a) = C a.1 :=
  (τ.commutes a).trans ((IsScalarTower.algebraMap_apply w340002 ℂ _ a).trans (MvPowerSeries.algebraMap_apply (R := ℂ) (A := ℂ)))
theorem w799797 {σ : Type} (b : σ) (a : ℂ) : coeff (.single b 1) (C a) = 0 := by classical simp [coeff_C]
theorem w387971 {σ : Type} [DecidableEq σ] (b c : σ) : coeff (.single b 1) (MvPowerSeries.X c : MvPowerSeries σ ℂ) =
    if b = c then 1 else 0 := by simp [coeff_X, Finsupp.single_left_inj]
theorem w807032 (c : w082618 m V x I τ) (b b') : coeff (.single b 1) (τ (m.z (I b'))) = if b = b' then 1 else 0 := by
  rw [c.2.2.2, map_add, w799797, w387971, zero_add]
theorem w158240 (h : w082618 m V x I τ) : ∃ c ∈ m.χ, T.ev x (v674267 m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem v592540 (u0 : w647341) (G : w161820 m V p) (c : w082618 m V x I τ) (δ : T.R →+ ℂ) (h1 : ∀ f g, δ (f * g) = T.ev x f * δ g + T.ev x g * δ f)
    (h2 : ∀ a, δ (algebraMap w340002 T.R a) = 0) (f : T.R) : δ f = ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b)) := by
  obtain ⟨k, hk, n⟩ := w158240 c
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev x).toRingHom
  obtain ⟨δ', e⟩ : ∃ δ' : T.R →+ ℂ, ∀ f, δ' f = δ f - ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b)) :=
    ⟨.mk' (fun f => δ f - ∑ b, coeff (.single b 1) (τ f) * δ (m.z (I b))) fun f g => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := (u0 T m V p G k hk I ℂ).1 δ' (fun f g => show _ = T.ev x f * δ' g + T.ev x g * δ' f by
    simp only [e, h1, map_mul, w629876, c.2.2.1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (fun a => by simp only [e, h2, w157881, w799797, zero_mul, Finset.sum_const_zero, sub_zero]) (fun b => by simp [e, w807032 c]) f
  exact sub_eq_zero.1 ((e f).symm.trans ((mul_eq_zero.1 (show T.ev x (v674267 m k I ^ N) * δ' f = 0 from hN)).resolve_left (by
    rw [map_pow]; exact pow_ne_zero N n)))
theorem w868153 (w454723 : w681509) (T : w534253) : ∃ γ : T.R →ₐ[w340002] Polynomial T.R, (∀ f x, (γ f).eval₂ (T.ev x : T.R →+* ℂ) 1 = T.ev x f) ∧
    ∀ j f, T.v593690 j f → γ f = Polynomial.monomial j f := by
  obtain ⟨h, ⟨γ, g⟩, -⟩ := w454723 T
  refine ⟨γ, fun f x => (g f x 1).trans (by rw [one_smul]), fun j f d => Polynomial.ext fun n => sub_eq_zero.1 (h _ fun x => ?_)⟩
  have := Polynomial.eq_of_infinite_eval_eq ((γ f).map (T.ev x : T.R →+* ℂ)) ((Polynomial.monomial j f).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s hs => by
      show _ = _
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_monomial, mul_comm]
      exact (g f x (Units.mk0 s hs)).trans (d _ x))
  rw [map_sub, sub_eq_zero]
  exact (Polynomial.coeff_map _ n).symm.trans ((congrArg (·.coeff n) this).trans (Polynomial.coeff_map _ n))
theorem w765984 {s : ℂˣ} {g : T.G} {Φ : w509195 T} (h : w497977 s g Φ) {j : ℕ} {f : T.R} (d : T.v593690 j f) : T.v593690 j (Φ f) := fun t y => by
  show T.ev (t • y) (Φ f) = t.1 ^ j * T.ev y (Φ f)
  rw [h, h, T.w067924, smul_comm]
  exact d t _
theorem w995280 (w454723 : w681509) {s : ℂˣ} {g a : T.G} {Φ : w509195 T} (h : w497977 s g Φ) {f : T.R} (e : T.ρ (g * a * g⁻¹) f = f) :
    T.ρ a (Φ f) = Φ f := sub_eq_zero.1 ((w454723 T).1 _ fun y => by
  rw [map_sub, sub_eq_zero, ← smul_inv_smul a y, T.w231077, h, h, ← T.w231077 (g * a * g⁻¹), e, T.w067924, mul_smul, mul_smul, inv_smul_smul])
theorem w648953 (u0 : w647341) (w454723 : w681509) : w878822 := fun T m V p G x I τ v c x1 tg => by
  obtain ⟨γ, g1, g2⟩ := w868153 w454723 T
  have w012213 : ∀ f, T.v593690 1 f → T.ev x f = ∑ b, coeff (.single b 1) (τ f) * T.ev x (m.z (I b)) := fun f d => by
    obtain ⟨E, e⟩ : ∃ E : T.R →+ ℂ, ∀ f, E f = (γ f).derivative.eval₂ (T.ev x : T.R →+* ℂ) 1 :=
      ⟨.mk' (fun f => (γ f).derivative.eval₂ (T.ev x : T.R →+* ℂ) 1) fun f g => by
        simp only [map_add, Polynomial.eval₂_add], fun _ => rfl⟩
    have e1 : ∀ f, T.v593690 1 f → E f = T.ev x f := fun f d => by simp [e, g2 1 f d, Polynomial.derivative_monomial]
    simpa only [e1 f d, e1 _ (m.w617143 _)] using v592540 u0 G c E (fun f g => by
      simp only [e, map_mul, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul, g1]; ring)
      (fun a => by simp [e]) f
  have w : ∀ i f, T.v593690 1 f → ∑ b : Fin T.n, coeff (.single b.succ 1) (τ f) * (v i (m.z (I b.succ)) -
      T.ev x (m.z (I b.succ)) * v i (m.z (I 0))) = v i f - T.ev x f * v i (m.z (I 0)) := fun i f d => by
    have : v i f = ∑ b, coeff (.single b 1) (τ f) * v i (m.z (I b)) := v592540 u0 G c (v i).toAddMonoidHom (tg.1 i) (fun a => by
      have := tg.1 i 1 1
      rw [mul_one, map_one (T.ev x), one_mul, left_eq_add] at this
      show v i _ = 0
      rw [Algebra.algebraMap_eq_smul_one, map_smul, this, smul_zero]) f
    rw [this, w012213 f d, Fin.sum_univ_succ, Fin.sum_univ_succ, x1]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  refine ⟨of fun b i => v i (m.z (I b.succ)) - T.ev x (m.z (I b.succ)) * v i (m.z (I 0)), fun z => ?_,
    fun s g F l pb fx h => Matrix.ext fun b i => ?_⟩
  · obtain ⟨u, u0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine u0 (tg.2 (-∑ i, u i * v i (m.z (I 0))) u fun j => ?_)
    have := congrArg ((fun b : Fin T.n => coeff (.single b.succ 1) (τ (m.z j))) ⬝ᵥ ·) e
    simp only [dotProduct_mulVec, dotProduct_zero] at this
    simp only [vecMul, dotProduct, of_apply, w _ _ (m.w617143 j)] at this
    rw [← this, neg_mul, neg_add_eq_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [mul_diagonal, Matrix.mul_apply]
    simp only [w293545, of_apply, sub_mul (coeff _ _), Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      w _ _ (w765984 pb (m.w617143 _)), h, pb x, fx, x1]
    ring

theorem w582664 {σ σ' : Type} [Finite σ] {S : Subring ℂ} {a : σ → MvPowerSeries σ' ℂ} (z : ∀ i, constantCoeff (a i) = 0)
    (h : ∀ i, a i ∈ w176785 S σ') : ∃ l : MvPowerSeries σ ℂ →ₐ[w340002] MvPowerSeries σ' ℂ, (∀ F, l F = subst a F) ∧
      (∀ F, constantCoeff (l F) = constantCoeff F) ∧ (∀ F ∈ w176785 S σ, l F ∈ w176785 S σ') ∧ ∀ c i, l (C c + .X i) = C c + a i := by
  have e := substAlgHom_apply (R := ℂ) (hasSubst_of_constantCoeff_zero z)
  exact ⟨(substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars w340002, e, fun F => (congrArg _ (e F)).trans (w370882 z F),
    fun F f => Set.mem_of_eq_of_mem (e F) (w360515 z h f), fun c i => (map_add _ _ _).trans
      (congrArg₂ _ ((e _).trans (subst_C c)) (substAlgHom_X (hasSubst_of_constantCoeff_zero z) i))⟩
theorem w320139 (w733006 : w211167) (G : w161820 m V p) (b : T.R →ₐ[w340002] ℂ) (h : ∀ i, b (m.z i) ∈ w340002) (f : T.R) : b f ∈ w340002 := by
  obtain ⟨j, hj⟩ := ((w733006 T m V p G).2.1 f).1
  have le : m.A V ⊤ ≤ w340002.toSubfield.toSubring.comap b.toRingHom := Subring.closure_le.2 (by
    rintro _ (⟨a, -, rfl⟩ | ⟨i, rfl⟩)
    exacts [show b (algebraMap w340002 T.R a) ∈ w340002 by rw [b.commutes]; exact a.2, h i])
  have : b (p ^ j * f) ∈ w340002 := mem_algebraicClosure_iff'.2 (isIntegral_trans (A := w340002) _
    (hj.map_of_comp_eq (b.toRingHom.restrict (m.A V ⊤) w340002 le) b.toRingHom rfl))
  rw [map_mul, map_pow, map_natCast] at this
  rw [← mul_div_cancel_left₀ (b f) (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero : (p : ℂ) ≠ 0))]
  exact div_mem this (pow_mem (natCast_mem _ p) j)
theorem w053239 {A : Subgroup T.G} (le : A ≤ m.Γ) {f : T.R} (h : f ∈ m.A V ⊤) : f ∈ m.B V A := Subring.subset_closure
  ⟨fun g a => (m.full f).2 ((Subring.closure_le (t := (Algebra.adjoin w340002 (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨a, -, rfl⟩ | h)
    exacts [Subalgebra.algebraMap_mem _ a, Algebra.subset_adjoin h]) h) g (le a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem w977503 (G : w161820 m V p) {π : ℂ} (h : π ^ (p - 1) = -p) : V.valuation p < 1 ∧ π ≠ 0 ∧ V.valuation π < 1 := by
  obtain ⟨hp, K, a, b, -, g⟩ := G
  have n : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  exact ⟨g.w420516.1, fun z => neg_ne_zero.2 (Nat.cast_ne_zero.2 hp.ne_zero) (by rw [← h, z, zero_pow n]),
    (pow_lt_one_iff n).1 (by rw [← map_pow, h, Valuation.map_neg]; exact g.w420516.1)⟩
theorem w237795 {a : ℂ} (h : V.valuation a < 1) : a ∈ V := (V.valuation_le_one_iff a).1 h.le
theorem w047662 {a b : ℂ} (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff b).2 k)

end w581521.w243304.w101995
