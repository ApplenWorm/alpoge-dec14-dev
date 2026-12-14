import P.M70861

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.W
open Polynomial Set Function w581521.w934757 w581521.w397618
variable {a : w272355} {k j : ℕ} {h : a.H} {γ : a.G}

def v081207 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem w129028 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (v081207 π u P).coeff i = π (P.coeff i) * u ^ i := by simp [v081207]
theorem w264927 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    v081207 π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [w129028, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem w044465 {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => w733208 fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace w649985
variable (S : w649985 a k)
theorem w435310 (c : w340002) : S.w279498 (k * 0) (algebraMap w340002 _ c) (algebraMap ℂ _ c.1) := by
  rw [w279498, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra w340002 S.F[X] :=
  { (mapRingHom S.ι).range.comap (v081207 S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.w435310 c).trans (by
      rw [pow_mul]))).trans (w264927 _ _ _ 0).symm)⟩ }
theorem w729313 : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = v081207 S.ψ (S.ω ^ k) P.1 :=
  v236714 (α := mapRingHom S.ι) (map_injective _ S.inj) ((v081207 S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.w729313.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem w183966 {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.w279498 (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [w129028, ← pow_mul]; rfl)
theorem w433839 (P : S.R) (i : ℕ) : S.w279498 (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [w279498, ← coeff_map, pow_mul, ← w129028]; exact congrArg (·.coeff i) (S.w729313.choose_spec P)
theorem w279498.co (u : S.w279498 (k * j) x h) (i : ℕ) : S.w279498 (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [w279498]]
def w279498.v454453 (u : S.w279498 (k * j) x h) : S.R := ⟨monomial j x, w183966.2 fun i => ⟨_, u.co i⟩⟩
theorem w122900 (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (w433839 P i).v454453 :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (w433839 P i).v454453) _).symm)
theorem w566179 {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := w183966.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (v081207 S.ψ (S.ω ^ k)) (RingHom.ext S.w729313.choose_spec)).coeff i
  rw [w129028, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem w811412 (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, w586492, u⟩ := u
    obtain ⟨f, w085608, v⟩ := v
    exact ⟨g * f, mul_ne_zero w586492 w085608, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, w253539, r, -⟩ := S.v885041
    obtain ⟨i, b, w277002, ⟨_, u⟩, _, v⟩ := S.w312644 (x / y ^ j)
    refine ⟨u.v454453, (monomial_eq_zero_iff _ _).not.2 w277002, ?_⟩
    convert mul_mem (r.pow j).v454453.2 v.v454453.2 using 1
    simp only [w279498.v454453, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j w253539)]
variable (S)
def X (_ : w649985 a k) : Type := ℂˣ × a.Y
def v482476 (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (w452934 S.w692588 γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem w492209 (γ β : a.G) (y : a.Y) : S.v482476 (γ * β) y = S.v482476 β y * S.v482476 γ (β • y) := Units.ext (by
  simp [v482476, S.w692588.2, mul_smul, a.w151792, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.v482476 γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [v482476, S.w692588.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.w492209 _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem w325812 (u : S.w279498 (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((w433839 P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[w340002] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (w325812 (S.w435310 c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem w819186 (u : S.w279498 (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (w325812 u e)).trans (eval₂_monomial _ _)
theorem v201174 : w954675 j (ev · P) ↔ ∃ x h, S.w279498 (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, w433839 P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (w044465 (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (w433839 P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [w819186 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem v777704 (s : Set S.R) (h : LinearIndepOn w340002 id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff w340002 _).1 fun Λ => by
    have := w044465 (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using v341924 (fun b => w433839 b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev w731930 (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := v081207 π (S.v511422 π ^ k)
theorem w506559 {w945614 : S.F →+* S.F} (e : ∀ x, π (π' x) = w945614 x) (P : S.F[X]) : w731930 π (w731930 π' P) = w731930 w945614 P :=
  Polynomial.ext fun i => by
    rw [w129028, w129028, w129028, show S.v511422 w945614 = S.v511422 π * π (S.v511422 π') by simp only [v511422, ← e]; exact S.w439131 π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem w982675 {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : w731930 π P = P :=
  Polynomial.ext fun i => by simp [w129028, S.w619518 e, e']
def v905798 (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, w731930 π P ∈ S.R) (m' : ∀ P ∈ S.R, w731930 π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((w731930 π).restrict _ _ m) ((w731930 π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((w506559 (w945614 := .id _) e P.1).trans (w982675 (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((w506559 (w945614 := .id _) e' P.1).trans (w982675 (fun _ => rfl) fun _ => rfl)))
theorem w727530 (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.w799196])
theorem w454735 (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.w799196])
theorem w677436 (γ : a.G) (c : w340002) : S.π γ (algebraMap w340002 _ c) = algebraMap w340002 _ c := S.ψ.injective (by
  rw [S.w799196, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem w668253 (γ : a.G) : ∀ P ∈ S.R, w731930 (S.π γ) P ∈ S.R := fun P u => w183966.2 fun i => ⟨_, by
  rw [w129028, ← pow_mul]; exact (w433839 ⟨P, u⟩ i).v276258 γ⟩
theorem w584693 (c : w340002) : w731930 π (algebraMap w340002 _ c) = C (π (algebraMap w340002 _ c)) := (w264927 _ _ _ 0).trans (by simp)
theorem w463210 {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.w387038 A w f) (v : a.w387038 A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.v164908 n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.w677902, ← S.w677902, ← e, map_mul, S.w799196, mul_left_comm]))
variable (S)
def w101655 : a.G →* (S.R ≃ₐ[w340002] S.R) := .mk' (fun γ => .ofRingEquiv (f := v905798 (fun x => by rw [w727530, mul_inv_cancel, w454735])
  (fun x => by rw [w727530, inv_mul_cancel, w454735]) (w668253 γ) (w668253 γ⁻¹)) fun c => Subtype.ext ((w584693 c).trans
    (congrArg C (w677436 γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (w506559 (w727530 γ β) P.1).symm
theorem w374334 (γ : a.G) (e : P.1 = monomial j x) : (S.w101655 γ P).1 = monomial j (S.π γ x * S.v511422 (S.π γ) ^ (k * j)) :=
  (congrArg (w731930 (S.π γ)) e).trans (by rw [w264927, pow_mul])
theorem w231077 (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.w101655 γ P) = ev y P := by
  rw [w122900 P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w819186 ((w433839 P i).v276258 γ) (S.w374334 γ rfl), w819186 (w433839 P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.v482476 γ y.2).1 ^ i = _
  have := w452934 S.w692588 γ (γ • y.2)
  simp only [map_mul, map_pow, a.w151792, v482476, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem w955998 (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.w101655 γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => w463210 e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (w982675 (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem w506093 {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem w348245 : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, w085608, u⟩ := w811412 p
  obtain ⟨g, w586492, v⟩ := w811412 q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.w506093 (mul_ne_zero w085608 w586492))]
theorem w225675 : IsIntegrallyClosed S.R := by
  have := S.w348245
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, w566179 (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem w819575 (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.w506093 (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem w101846 (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), w954675 j (ev · f) ∧ w954675 j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, w277002, ⟨_, u⟩, _, v⟩ := S.w312644 x
    exact ⟨j, v.v454453, u.v454453, v201174.2 ⟨_, _, v, rfl⟩, v201174.2 ⟨_, _, u, rfl⟩, ((S.w819575 j _ b).trans (by
      rw [mul_div_cancel_right₀ _ w277002])).symm⟩
  obtain ⟨x, -, -, u⟩ := v201174.1 u
  obtain ⟨y, -, -, v⟩ := v201174.1 v
  exact ⟨x / y, by rw [e, u, v, w819575]⟩
theorem v072991 : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.w107538 p).1).toIntLinearMap
    fun x y => ((S.co.w107538 p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.v113546 (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem w647708 : ∃ q : S.R × S.Fˣ, w954675 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, w253539, r, -⟩ := S.v885041
  exact ⟨((r.pow 1).v454453, (Units.mk0 y w253539)⁻¹), v201174.2 ⟨_, _, r.pow 1, rfl⟩, by simp [w279498.v454453, monomial_mul_C, w253539]; rfl⟩
def T : w534253 where
  X := S.X
  R := S.R
  w225675 := S.w225675
  ev := ev
  w779923 f := ⟨_, _, fun i => v201174.2 ⟨_, _, w433839 f i, rfl⟩, w122900 f⟩
  ind := v777704
  Ω := S.Ω
  w348245 := S.w348245
  F := S.F
  φ := S.e.comp C
  w101846 := S.w101846
  G := a.G
  w067924 _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.w101655
  w231077 := S.w231077
  Op := a.Op
  up := a.up
  w955998 := S.w955998
  n := a.n
  k := k
  kpos := S.v885041.1
  d := S.v072991.choose
  ν := S.w647708.choose.1
  w450665 := ⟨fun z => X_ne_zero (S.w647708.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.w647708.choose_spec.1⟩
  h := S.w647708.choose.2
theorem w907786 (y : Fin a.n → S.F) : S.T.w907786 y = S.e (monomial 1 (S.v409239 y ^ k)) := by
  show S.e S.w647708.choose.1.1 * S.e (C (S.w647708.choose.2.1 * (Matrix.of fun p b => S.v072991.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.w647708.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.v072991.choose_spec, v409239]
theorem w007888 {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = w731930 π P.1)
    (c : ∀ c : w340002, ∃ c' : w340002, c'.1 = σ c ∧ π (algebraMap w340002 _ c) = algebraMap w340002 _ c') : S.T.w926396 σ Φ := by
  have := S.w348245
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (w731930 π P) := fun P => by
    obtain ⟨g, w586492, u⟩ := w811412 P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (w731930 π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.w506093 w586492)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((w584693 b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := v201174.1 u
    have e := (h f).trans ((congrArg _ u).trans (w264927 _ _ _ _))
    exact v201174.2 ⟨_, _, w433839 (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((w264927 _ _ _ 0).trans (by simp)))))
  refine (S.w907786 _).trans (Eq.trans ?_ ((congrArg _ (S.w907786 y)).trans (q _)).symm)
  rw [w264927, w439131, mul_pow, map_pow, pow_one, mul_comm]
end w649985

end w581521.v132643.W
