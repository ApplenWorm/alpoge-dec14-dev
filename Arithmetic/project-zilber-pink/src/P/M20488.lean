import P.M17177

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.W.w649985
open Polynomial Set Function w581521.w934757 w581521.w397618
variable {a : w272355} {k j : ℕ} {h : a.H} {γ : a.G} {S : w649985 a k} {x : S.F} {P : S.R} {κ : Type} {Z : κ → a.H} {V : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {e : ℕ} {χ : Finset (κ →₀ ℕ)}

theorem w613058 (u : S.w279498 (k * j) x h) (f : a.j γ ^ (k * j) * a.π γ h = h) (e : P.1 = monomial j x) : S.w101655 γ P = P :=
  Subtype.ext ((S.w374334 γ e).trans (by rw [((u.v276258 γ).eq u).1 f, e]))
theorem w017498 {A : Subgroup a.G} (f : ∀ γ ∈ A, S.w101655 γ P = P) (i : ℕ) : a.w387038 A (k * i) ((S.r P).coeff i) := fun γ m =>
  (((w433839 P i).v276258 γ).eq (w433839 P i)).2 (by
    rw [pow_mul, ← w129028]; exact congrArg (fun Q : S.R => Q.1.coeff i) (f γ m))
theorem w126283 {u : S.F} (h : ∀ i, π (V i) * u = V i) (i l : κ) : π (V i / V l) = V i / V l := by
  by_cases z : u = 0
  · simp [show V l = 0 by rw [← h l, z, mul_zero]]
  rw [map_div₀, ← mul_div_mul_right _ _ z, h, h]
theorem w279498.v964276 {w : ℕ} {y : S.F} {g : a.H} (u : S.w279498 w x h) (v : S.w279498 w y g) (n : g ≠ 0) : S.ψ (x / y) * S.ι g = S.ι h := by
  rw [u, v, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (mt v.z.2 n)]
variable (S) in
def v031281 (y : a.Y) : Subring S.M where
  carrier := {m | ∃ j b g f, S.w279498 (k * j) b g ∧ a.ev y g ≠ 0 ∧ m * S.ι g = S.ι f}
  mul_mem' := by
    rintro _ _ ⟨_, _, _, f, u, n, p⟩ ⟨_, _, _, f', v, n', q⟩
    exact ⟨_, _, _, f * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by rw [map_mul, map_mul, ← p, ← q]; ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, g, f, u, n, p⟩ ⟨_, _, g', f', v, n', q⟩
    exact ⟨_, _, _, f * g' + g * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by simp only [map_mul, map_add, ← p, ← q]; ring⟩
  one_mem' := ⟨0, 1, 1, 1, by simp [w279498], by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, 1, 0, by simp [w279498], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨_, _, _, f, u, n, p⟩
    exact ⟨_, _, _, -f, u, n, by rw [neg_mul, p, map_neg]⟩
theorem w861258 {y : a.Y} {t : Fin a.n → S.M} (h : ∀ b, t b ∈ S.v031281 y) : S.v407895 t ∈ S.v031281 y := by
  rw [v568754.v407895, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
  obtain ⟨_, _, g, f, u, n, p⟩ := h b
  refine ⟨_, _, _, a.d (σ b) f * g - f * a.d (σ b) g, mul_add k _ _ ▸ u.mul u, by simp [n], ?_⟩
  simp only [map_mul, map_sub, ← (S.w107538 _).2, ← p, (S.w107538 _).1.2, Matrix.of_apply, RingHom.id_apply]
  ring
variable (S) in
def v129527 (y : a.Y) : Subalgebra w340002 S.F :=
  { (S.v031281 y).comap S.ψ with algebraMap_mem' := fun c => ⟨0, 1, 1, _, by simp [w279498], by simp, by simpa [w279498] using (S.w435310 c).symm⟩ }
theorem v807956 {N : Type} [CommRing N] [Algebra w340002 N] (y : S.X) (τ : S.R →ₐ[w340002] N) (u : ∀ g, ev y g ≠ 0 → IsUnit (τ g)) :
    (∀ c : S.v129527 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1) ∧
      ∃ θ : S.v129527 y.2 →ₐ[w340002] N, ∀ c (f g : S.R), C c.1 * g.1 = f.1 → θ c * τ g = τ f := by
  have q : ∀ c : S.v129527 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1 := fun ⟨c, j, b, g, f, v, n, p⟩ =>
    ⟨w279498.v454453 (j := j) (x := c * b) (h := f) (by rw [w279498, ← p, v, map_mul, mul_assoc]), v.v454453, (w819186 v rfl y).trans_ne
      (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero)), C_mul_monomial⟩
  obtain ⟨θ, t⟩ := w141689 (i := S.R.val.toRingHom) Subtype.val_injective (C.comp (S.v129527 y.2).val.toRingHom) τ.toRingHom
    fun c => (q c).imp fun f => .imp fun g w => ⟨u g w.1, w.2⟩
  exact ⟨q, ⟨θ, fun c => by simpa using t (algebraMap w340002 _ c) (algebraMap w340002 _ c) 1 (mul_one _)⟩, t⟩
theorem w406945 (r : ∀ i, S.w279498 (k * 1) (V i) (Z i)) {I : Fin (a.n + 1) → κ} (n : Z (I 0) ≠ 0) : S.w279498 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.v409239 (fun b => V (I b.succ) / V (I 0)) ^ k) (a.v778588 (Z ∘ I) ^ k) := by
  rw [w279498, map_pow, S.w141028 (f := Z ∘ I) n fun i => (r (I i)).v964276 (r _) n, S.w404621, comp_apply, r, map_mul, map_pow, map_pow]
  ring
theorem w786356 (r : ∀ i, S.w279498 (k * 1) (V i) (Z i)) (y : S.X) {I : Fin (a.n + 1) → κ} (n : a.ev y.2 (Z (I 0)) ≠ 0)
    (n' : a.ev y.2 (a.v778588 (Z ∘ I)) ≠ 0) : ∃! τ : S.R →ₐ[w340002] MvPowerSeries (Fin a.n) ℂ,
      (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧ τ (r (I 0)).v454453 = .C (ev y (r (I 0)).v454453) ∧
        ∀ b, τ (r (I b.succ)).v454453 = .C (ev y (r (I b.succ)).v454453) + .X b := by
  have z0 : Z (I 0) ≠ 0 := fun z => n (by rw [z, map_zero])
  have v0 := mt (r _).z.2 z0
  have w := S.w141028 (f := Z ∘ I) z0 fun i => (r (I i)).v964276 (r _) z0
  have o := right_ne_zero_of_mul (w.symm.trans_ne (S.v164908 fun z => n' (by rw [z, map_zero])))
  obtain ⟨D, co⟩ := S.v724479 S.cof o
  have m : ∀ {j x h}, S.w279498 (k * j) x h → x / V (I 0) ^ j ∈ S.v129527 y.2 := fun {j} _ _ u =>
    have := (mul_one k ▸ r (I 0) :).pow j
    ⟨j, _, _, _, this, by simp [n], u.v964276 this (pow_ne_zero _ z0)⟩
  have h1 := fun b : Fin a.n => (pow_one (V (I 0)) ▸ m (r (I b.succ)) :)
  have s0 := (w819186 (P := (r (I 0)).v454453) (r _) rfl y).trans_ne (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero))
  have e1 : ∀ b : Fin a.n, C (V (I b.succ) / V (I 0)) * (r (I 0)).v454453.1 = (r (I b.succ)).v454453.1 := fun b =>
    C_mul_monomial.trans (congrArg _ (div_mul_cancel₀ _ v0))
  have e2 : ∀ {j x h} (u : S.w279498 (k * j) x h), C (x / V (I 0) ^ j) * ((r (I 0)).v454453 ^ j).1 = u.v454453.1 := fun u => by
    simp [w279498.v454453, monomial_pow, C_mul_monomial, v0]
  obtain ⟨q, ε, hε⟩ := v807956 y (ev y) fun _ => Ne.isUnit
  obtain ⟨θ, ⟨t0, t1, t2⟩, un⟩ := co.w362676 (S.v129527 y.2) h1 (fun b c u => by
    have := co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.w107538 p).1.1], by simp [(S.w107538 p).1.2]⟩) S.ψ.injective
      (update (fun b => V (I b.succ) / V (I 0)) b c)
    rw [show (Matrix.of fun p l => D p (update (fun b => V (I b.succ) / V (I 0)) b c l)) =
      (1 : Matrix _ _ _).updateCol b fun p => D p c from Matrix.ext fun p l => by
        simp only [Matrix.of_apply, update_apply, Matrix.updateCol_apply, apply_ite (D p), co.dt, Matrix.one_apply, eq_comm],
      ← Matrix.cramer_apply, Matrix.cramer_one] at this
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 S.v885041.1
    refine (congrArg (· ∈ S.v031281 y.2) ((inv_mul_eq_iff_eq_mul₀ o).2 this)).mp (mul_mem ⟨_, _, _, Z (I 0) ^ (a.n + 1) *
      a.v778588 (Z ∘ I) ^ l, w406945 r z0, by simp [n'], ?_⟩ (w861258 fun i => ?_))
    · rw [inv_mul_eq_iff_eq_mul₀ o, congrArg (a.v778588 (Z ∘ I) ^ ·) hl, pow_succ', map_mul, w, map_mul, map_pow _ (Z _), comp_apply]
      ring
    · rw [update_apply]
      split_ifs
      exacts [u, h1 i]) ε (inv_ne_zero s0)
  have key : ∀ τ : S.R →ₐ[w340002] MvPowerSeries (Fin a.n) ℂ, (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧
      τ (r (I 0)).v454453 = .C (ev y (r (I 0)).v454453) ∧ (∀ b, τ (r (I b.succ)).v454453 = .C (ev y (r (I b.succ)).v454453) + .X b) →
      ∀ {j x h} (u : S.w279498 (k * j) x h), τ u.v454453 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).v454453) ^ j := fun τ ⟨p1, p2, w042049⟩ _ _ _ u => by
    obtain ⟨-, θ', t⟩ := v807956 y τ fun g n => MvPowerSeries.isUnit_iff_constantCoeff.2 ((p1 g).trans_ne n).isUnit
    rw [← t ⟨_, m u⟩ _ _ (e2 u), map_pow, p2, ← un θ'.toRingHom ⟨fun c => (θ'.commutes c).trans
      (show algebraMap ℂ _ c.1 = _ from MvPowerSeries.algebraMap_apply), fun c => (q c).elim fun f ⟨g, n, e⟩ => mul_right_cancel₀ n (by
      rw [hε c f g e, ← p1, ← p1, ← map_mul, ← t c f g e]; rfl), fun b => (s0.isUnit.map MvPowerSeries.C).mul_right_cancel (by
      rw [add_mul, mul_right_comm, ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul, ← w042049,
        ← p2, ← t ⟨_, h1 b⟩ _ _ (e1 b)]; rfl)⟩]
    rfl
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' u v => AlgHom.ext fun f => by
    rw [w122900 f, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (key τ u _).trans (key τ' v _).symm
  have w706241 := map_injective (S.v129527 y.2).val.toRingHom Subtype.val_injective
  obtain ⟨μ, hμ⟩ := v236714 (α := mapRingHom (S.v129527 y.2).val.toRingHom) w706241 ((v081207 (.id _) (V (I 0))⁻¹).comp S.R.val.toRingHom) fun P =>
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, m (w433839 P i)⟩, ((w129028 _ _ _ _).trans (by rw [inv_pow, ← div_eq_mul_inv]; rfl)).symm⟩
  obtain ⟨τ, p⟩ : ∃ τ : S.R →+* MvPowerSeries (Fin a.n) ℂ, ∀ {j x h} (u : S.w279498 (k * j) x h),
      τ u.v454453 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).v454453) ^ j :=
    ⟨(eval₂RingHom θ (.C (ev y (r (I 0)).v454453))).comp μ, fun {j} _ _ u => (congrArg (eval₂ _ _) (show μ u.v454453 =
      monomial j ⟨_, m u⟩ from w706241 ((hμ _).trans ((w264927 _ _ _ _).trans (by simp [div_eq_mul_inv]))))).trans
        (eval₂_monomial _ _)⟩
  refine ⟨⟨τ, fun c => (p (S.w435310 c)).trans ?_⟩, fun f => ?_, (p _).trans ?_, fun b => (p _).trans ?_⟩
  · rw [pow_zero (MvPowerSeries.C _), mul_one]
    exact (congrArg θ (Subtype.ext (by simp))).trans ((t0 c).trans (MvPowerSeries.algebraMap_apply (R := ℂ)).symm)
  · rw [w122900 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (p _)).trans (by simp [t1, ← hε ⟨_, m (w433839 f i)⟩ _ _ (e2 _)])
  · rw [show (⟨_, m (r (I 0))⟩ : S.v129527 y.2) = 1 from Subtype.ext (by simp [v0]), map_one, one_mul, pow_one]
  · rw [show (⟨_, m (r (I b.succ))⟩ : S.v129527 y.2) = ⟨_, h1 b⟩ from Subtype.ext (by simp), t2, pow_one, add_mul, mul_right_comm,
      ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul]

variable [Fintype κ]
theorem w195755 (r : ∀ i, S.w279498 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ w340002} (q : Q.IsHomogeneous j) :
    (MvPolynomial.aeval (fun i => (r i).v454453) Q).1 = monomial j (MvPolynomial.aeval V Q) := by
  rw [← C_mul_X_pow_eq_monomial, show C (MvPolynomial.aeval V Q) = _ from MvPolynomial.comp_aeval_apply V CAlgHom Q, ← w176056 q]
  exact (MvPolynomial.comp_aeval_apply _ S.R.val Q).trans (congrArg (MvPolynomial.aeval · Q)
    (funext fun i => C_mul_X_eq_monomial.symm))
theorem w546192 (r : ∀ i, S.w279498 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j)
    (u : S.w279498 (k * j) x (MvPolynomial.aeval Z Q)) (Λ : ℂ →ₗ[w340002] w340002) : MvPolynomial.aeval V (v325187 Λ Q) = Λ 1 • x := by
  obtain ⟨L, l⟩ := S.v424999 Λ
  rw [w279498, w653068 r q, mul_one, mul_left_inj' (pow_ne_zero _ S.w322938.1)] at u
  rw [← l.v751435, u, ← l, map_one, one_mul]
variable (Γ Z V e χ) in
structure w064955 : Prop where
  re : ∀ i, S.w279498 (k * 1) (V i) (Z i)
  op : Γ ∈ a.Op ∧ ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  w357546 : ∀ i, a.w387038 Γ (k * 1) (Z i)
  full : ∀ j f, a.w387038 Γ (k * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ f = MvPolynomial.aeval Z P
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  w603763 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.w387038 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  wz : ∀ y, ∃ I, a.ev y (Z (I 0)) ≠ 0 ∧ a.ev y (a.v778588 (Z ∘ I)) ≠ 0
  w872670 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  p1 : ∀ y, ∃ c ∈ χ, ∀ i ∈ c.support, a.ev y (Z i) ≠ 0
  p2 : ∀ w : κ → ℂ, (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) → (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j →
    MvPolynomial.aeval Z P = 0 → MvPolynomial.aeval w P = 0) → ∃ y : S.X, ∀ i, w i = a.ev y.2 (Z i) * y.1.1 ^ 1
namespace w064955
variable (m : w064955 Z V Γ e χ)
include m
theorem v062926 (g : γ ∈ Γ) (i : κ) : S.w101655 γ (m.re i).v454453 = (m.re i).v454453 := w613058 (m.re i) (m.w357546 i γ g) rfl
theorem w350270 (f : S.R) : (∀ γ ∈ Γ, S.w101655 γ f = f) ↔ f ∈ Algebra.adjoin w340002 (range fun i => (m.re i).v454453) := by
  refine ⟨fun u => ?_, fun u γ g => Algebra.adjoin_le (S := AlgHom.equalizer (S.w101655 γ).toAlgHom (.id _ _))
    (range_subset_iff.2 (m.v062926 g)) u⟩
  obtain ⟨Λ, l⟩ := (Algebra.linearMap w340002 ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap w340002 ℂ).injective)
  rw [w122900 f]
  refine sum_mem fun i _ => (m.full i _ (w017498 u i)).elim fun Q q => w471619.2 ⟨v325187 Λ Q, Subtype.ext ?_⟩
  rw [w195755 m.re (w440622 Λ q.1), w546192 m.re q.1 (q.2 ▸ w433839 f i), show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul]
  rfl
theorem v709014 {A : Subgroup a.G} (o : A ∈ a.Op) (l : A ≤ Γ) (y y' : S.X) (u : ∀ f, (∀ γ ∈ A, S.w101655 γ f = f) → ev y' f = ev y f) :
    ∃ g ∈ A, y' = g • y := by
  obtain ⟨g, b, p⟩ : ∃ g ∈ A, y'.2 = g • y.2 := by_contra fun n => by
    obtain ⟨i, f, f1, f2, w207706⟩ := m.w603763 A l _ _ fun g b p => n ⟨g, b, p⟩
    obtain ⟨_, c, x, h, q, w⟩ := S.w195137 o (mul_comm i k ▸ w638585 f1 k)
    have : ∀ y : S.X, a.ev y.2 f ^ k * y.1.1 ^ i = ∑ l, c l * ev y (q l).1.v454453 := fun y => by
      simp only [← map_pow, w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc, fun l => w819186 (q l).1
        (P := (q l).1.v454453) rfl y]
    refine mul_ne_zero (pow_ne_zero k f2) (pow_ne_zero i y'.1.ne_zero) ?_
    rw [this, Finset.sum_congr rfl fun l _ => congrArg _ (u _ fun γ g => Subtype.ext ((S.w374334 γ rfl).trans
      (congrArg _ ((q l).2 γ g)))), ← this, w207706, zero_pow S.v885041.1.ne', zero_mul]
  obtain ⟨I, n, -⟩ := m.wz y'.2
  have := (u _ fun γ g => m.v062926 (l g) (I 0)).trans (S.w231077 g _ y).symm
  rw [m.v062926 (l b), w819186 (m.re _) rfl, w819186 (m.re _) rfl, pow_one, pow_one] at this
  exact ⟨g, b, Prod.ext (Units.ext (mul_left_cancel₀ n (this.trans (congrArg (a.ev · _ * _) p.symm)))) p⟩
theorem w715738 (w : κ → ℂ) : (∃ y, w = fun i => ev y (m.re i).v454453) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ w340002, MvPolynomial.aeval (fun i => (m.re i).v454453) P = 0 → MvPolynomial.aeval w P = 0 := by
  refine ⟨?_, fun ⟨c, u⟩ => (m.p2 w c fun j P p z => by_contra fun n => (w500416 n).elim fun Λ t => t (u _ (Subtype.ext ?_))).imp
    fun y t => funext fun i => (t i).trans (w819186 (m.re i) rfl y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(m.p1 y.2).imp fun c u => ⟨u.1, fun i v => (w819186 (m.re i) rfl y).trans_ne (mul_ne_zero (u.2 i v)
      (pow_ne_zero _ y.1.ne_zero))⟩, fun P p => (MvPolynomial.comp_aeval_apply _ (ev y) P).symm.trans (by rw [p, map_zero])⟩
  · rw [w195755 m.re (w440622 Λ p), w546192 m.re p (x := 0) (by simp [w279498, z]), smul_zero, map_zero]
    rfl
theorem w303124 (I : Fin (a.n + 1) → κ) : ∃ h, S.w279498 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.v409239 (fun b => V (I b.succ) / V (I 0)) ^ k) h := by
  by_cases z : Z (I 0) = 0
  exacts [⟨0, by simp [w279498, (m.re _).z.1 z, S.v885041.1.ne']⟩, ⟨_, w406945 m.re z⟩]
theorem w317134 (I : Fin (a.n + 1) → κ) (g : γ ∈ Γ) : S.w101655 γ (m.w303124 I).choose_spec.v454453 = (m.w303124 I).choose_spec.v454453 := by
  have u := fun i => (((m.re i).v276258 γ).eq (m.re i)).1 (m.w357546 i γ g)
  have := S.w439131 (S.π γ) fun b => V (I b.succ) / V (I 0)
  simp only [w126283 u] at this
  refine Subtype.ext ((S.w374334 γ rfl).trans (congrArg _ (Eq.trans ?_ (congrArg₂ (· ^ _ * · ^ k) (u (I 0)) this.symm))))
  simp only [map_mul, map_pow]
  ring
def w457948 : S.T.w558391 where
  κ := κ
  z i := (m.re i).v454453
  w617143 i := v201174.2 ⟨_, _, m.re i, rfl⟩
  Γ := Γ
  op := m.op
  full := m.w350270
  free g b x _ h := m.free g b x.2 (congrArg Prod.snd h)
  sep _ := m.v709014
  e := e
  χ := χ
  w872670 := m.w872670
  w715738 := m.w715738
  J I := (m.w303124 I).choose_spec.v454453
  jac I t h := by
    obtain rfl : t = fun b => V (I b.succ) / V (I 0) := funext fun b => (S.e.comp C).injective ((h b).trans (S.w819575 1 _ _))
    refine Eq.trans ?_ (congrArg (S.e (monomial 1 (V (I 0))) ^ (k * (a.n + 1)) * ·) (S.w907786 _).symm)
    simp only [← map_pow, ← map_mul, monomial_pow, monomial_mul_monomial, one_mul]
    rfl
  w353905 I _ := m.w317134 I
  w729444 y := (m.wz y.2).imp fun I n => ⟨(map_mul (ev y) _ _).trans_ne (mul_ne_zero ((w819186 (m.re _) rfl y).trans_ne
    (mul_ne_zero n.1 (pow_ne_zero _ y.1.ne_zero))) ((w819186 (w406945 m.re fun z => n.1 (by rw [z, map_zero])) rfl y).trans_ne
    (mul_ne_zero (by simp [n.2]) (pow_ne_zero _ y.1.ne_zero)))), w786356 m.re y n.1 n.2⟩
theorem w761811 : m.w457948.e = e := rfl
end w064955

end w581521.v132643.W.w649985
