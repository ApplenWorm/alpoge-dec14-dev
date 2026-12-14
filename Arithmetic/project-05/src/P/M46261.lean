import P.M44166
import P.M60240

section

open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : w982096}
  [NumberField M] {E : ℚ → w456366} {θ : w882018 n →
    w456366} {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)}
  {θ' : w882018 n' → w456366} {Φ' : w558530 M →* AddMonoid.End
    (w882018 n' ⧸ w429632 n')} {e : w456366 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem w329547 (k : ℕ) (a : w882018 n) :
    w940000 (k • a) = (k : ℝ) • w940000 a := by ext <;> simp [w940000]

omit [DecidableEq n'] [Fintype n'] in
theorem w322212 (φ : w882018 n →ₗ[ℚ] w882018 n') :
    ∃ T : w340506 n →L[ℝ] w340506 n', ∀ a, T (w940000 a) = w940000 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => w940000 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' w940000 w146870).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' w940000 w146870).toRatLinearMap.comp φ) fun i => by
      have : w940000 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [w940000, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (w940000 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem w995127 (h : w021954 Ω) (l : (n → ℤ) × (n → ℤ)) :
    w360844 1 ((2 : ℝ) • w099752 l) (w498431 Ω) = w498431 Ω := by
  have := h.w065110 ((2 : ℤ) • l)
  rw [w896139, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem w303188 (h : w021954 Ω) {u l : w882018 n}
    (hu : 2 • u ∈ w429632 n) (hl : l ∈ w429632 n) :
    w360844 1 (w940000 (2 • l)) (w360844 1 (w940000 u) (w498431 Ω)) =
      w360844 1 (w940000 u) (w498431 Ω) := by
  obtain ⟨z, hz⟩ := w639137 hu hl
  obtain ⟨x, hx⟩ := w145018.1 hl
  have := w089151 1 (w940000 u) (w940000 (2 • l)) (w498431 Ω)
  rw [w329547 2 l, hx, Nat.cast_ofNat,
    w995127 h] at this
  rw [w089151, w329547 2 l, hx, Nat.cast_ofNat, this,
    add_comm, w925503 (w940000 u)]
  congr 1
  refine w205253 z ?_
  rw [← hx, w478646, w925503, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← w333700, w329547, w478646]
  push_cast
  ring

theorem w214839 (h : w250265 Ω Ω' φ N) (w976298 : w021954 Ω)
    (w492681 : w021954 Ω') : ∃ T : ι → w340506 n → w340506 n',
    (∀ i a, T i (w940000 a) = w940000 (φ i a)) ∧ ∀ u : ι → w882018 n',
      (∀ i, 2 • u i ∈ w429632 n') →
      w547856 Ω 1 (fun a => ∏ i, w360844 1 (w940000 (u i)) (w498431 Ω')
        (T i a)) ∧ ∀ l, w360844 1 (((2 * N : ℕ) : ℝ) • w099752 l)
        (fun a => ∏ i, w360844 1 (w940000 (u i)) (w498431 Ω') (T i a)) = fun a => ∏ i,
          w360844 1 (w940000 (u i)) (w498431 Ω') (T i a) := by
  choose T hT using fun i => w322212 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, w040172 (T i x) (T i y) = w040172 x y :=
    fun x y => w985038.induction_on₂
    (p := fun x y => ∑ i, w040172 (T i x) (T i y) = w040172 x y)
    (isClosed_eq (by unfold w040172; fun_prop) (by
      unfold w040172; fun_prop)) (fun a b => by
      simp only [hT, w333700]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨w547856.v227210 w976298 (l := fun _ => 1) (fun _ =>
    w492681)
    (fun _ => w492681.w515119.w360844 w492681 _) (fun i =>
      (T i).toLinearMap) A (fun i x => w985038.induction_on
      (p := fun x => w635763 Ω' (T i x) = A i *ᵥ w635763 Ω x) x
      (isClosed_eq (by unfold w635763 w903786; fun_prop) (by
        unfold w635763 w903786; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := w877994 (w545310 l)
  have w247127 := w145018.2 ⟨l, hw⟩
  rw [w360844, ← s, ← hw, ← w329547, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, w244397 (∑ i, f i) = ∏ i, w244397 (f i) from fun f => by
      rw [w244397, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (w303188 w492681 (hu i) (h.den i w w247127)) _

noncomputable def w804079 (E : ℚ → w456366) (θ : w882018 n →
    w456366) (b a : w882018 n) : w456366 := E (w126535 b a) * θ (a + b)

omit [DecidableEq n] in
theorem w676362 (k : w246677 e Ω c E θ) (b a : w882018 n) :
    w360844 1 (w940000 b) (w498431 Ω) (w940000 a) = c * e
      (w804079 E θ b a) := by
  rw [w360844, ← w146870, k.w456816, w804079, map_mul, k.ex,
    w333700, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem w771961 (k : w246677 e Ω c E θ) (a : w882018 n)
    (b : v892385 n 2) :
    w456002 2 Ω (w940000 ((2 : ℚ)⁻¹ • a)) b = c * e (w804079 E θ
      (w560311 b) a) := by
  rw [w456002, ← w329547, ← w859355,
    w676362 k, two_nsmul, ← add_smul]
  norm_num

theorem w229436 (k : w246677 e Ω c E θ) (a : w882018 n) :
    ∃ b : v892385 n 2, c * e (w804079 E θ (w560311 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.w023966 even_two two_ne_zero _)).imp fun b h =>
    w771961 k a b ▸ h

theorem w250265.w681398 (h : w250265 Ω Ω' φ N) (w976298 : w021954 Ω)
    (k' : w246677 e Ω' c' E θ') :
    ∃ (y : w882018 n) (u : w882018 n') (d : ℂ), (2 * N) • y ∈ w429632 n ∧
      2 • u ∈ w429632 n' ∧
      ∀ a, w498431 Ω (w940000 a) = d * e (∑ b : v892385 n (2 * N),
        let x := (2 * N) • w560311 b
        E (x.1 ⬝ᵥ x.2 + w126535 x a + w126535 y (a + x)) *
          ∏ i, E (w126535 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := w214839 h w976298 k'.sg
  obtain ⟨β, hβ⟩ := w229436 k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => w560311 β) fun i => w664965 two_ne_zero _
  have v : ∀ a, ∏ i, w360844 1 (w940000 (w560311 β)) (w498431 Ω')
    (T i (w940000 a)) =
      c' ^ Fintype.card ι * e (∏ i, w804079 E θ' (w560311 β) (φ i a)) :=
        fun a => by
    simp only [t1, w676362 k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, w360844 1 (w940000 (w560311 β)) (w498431 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (w940000 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using w783622 w976298 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (w929528 (m := 2 * N) (F := F)) (w940000 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-w560311 b, w560311 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (w664965 N2
      b), w664965 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (w940000 (a - w560311 b))
  rw [Pi.smul_apply, w360844, ← w859355, ← w146870,
    sub_add_cancel, w333700, smul_eq_mul, w377745,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (w232323 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : w099752 (w881019 x) = w940000 ((2 * N) • w560311 x) := by
    rw [w329547, w859355,
      w881204, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((w881019 x).1 ⬝ᵥ (w881019 x).2 : ℤ) : ℂ) =
      (((2 * N) • w560311 x).1 ⬝ᵥ ((2 * N) • w560311 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • w560311 x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [w881019, dotProduct]
  simp only [Pi.smul_apply, w007435, w360844, smul_eq_mul, e₁, e₂,
    ← w859355, ← w146870, w333700, v]
  generalize (2 * N) • w560311 x = w, w560311 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← w928827, ← w928827, mul_left_comm (c' ^ _), ← mul_assoc (w244397 _) (w244397 _),
      ← w928827]
  congr 2
  simp only [w126535, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end w403962.w732699

end

section

open w403962.v227629 w403962.w738372
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace w403962.w732699

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w982096} [NumberField M] {e : w481216 →+* ℂ} {ε : ℚ →
    w481216}
section
variable (q : n ≃ n')

def w720387 (a : w340506 n') : w340506 n := (a.1 ∘ q, a.2 ∘ q)

def w517304 : w882018 n' →ₗ[ℚ] w882018 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w549929 (a : w340506 n) : w720387 q (w720387 q.symm a) = a := by
  ext <;> simp [w720387]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w263232 (a : w882018 n) :
    w517304 q (w517304 q.symm a) = a := by ext <;> simp [w517304]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem w169599 {a : w882018 n'} (h : a ∈ w429632 n') :
    w517304 q a ∈ w429632 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w577789 (a b : w340506 n') :
    w040172 (w720387 q a) (w720387 q b) = w040172 a b := by
  simp only [w040172, w720387, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem w720063 (a b : w882018 n') :
    w126535 (w517304 q a) (w517304 q b) = w126535 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem w880984 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem w564860 (Ω : Matrix n' n' ℂ) (a : w340506 n') :
    w635763 (Ω.submatrix q q) (w720387 q a) = w635763 Ω a ∘ q :=
  congrArg (· + w903786 a.2 ∘ q) (w880984 q Ω (w903786 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem w379118 (Ω : Matrix n' n' ℂ) (a : w340506 n') :
    w903786 (w720387 q a).1 ⬝ᵥ w635763 (Ω.submatrix q q)
      (w720387 q a) = w903786 a.1 ⬝ᵥ w635763 Ω a := by
  rw [w564860]
  exact comp_equiv_dotProduct_comp_equiv (w903786 a.1) (w635763 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem w796828 (Ω : Matrix n' n' ℂ) (a : w340506 n') :
    w498431 (Ω.submatrix q q) (w720387 q a) = w498431 Ω a := by
  rw [w498431, w498431, w379118, w564860]
  congr 1
  unfold w798998
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg w244397 ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (w635763 Ω a ∘ q)) (w880984 q Ω fun i => (l i : ℂ))

theorem w788596 (h : w021954 Ω') : w021954 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w727386 {F : w340506 n' →
    ℂ} (h : w967834 Ω' (w429632 n') F) :
    w967834 (Ω'.submatrix q q) (w429632 n) fun a => F (w720387 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = w720387 q x := ⟨_, (w549929 q a).symm⟩
    have := w549929 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, w379118, f2]
    rw [w564860]
    congr 2
    funext i
    simp
  · refine (s _ (w169599 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (w720387 q.symm a)
    simp only [w360844, Pi.smul_apply] at this ⊢
    rw [← this, ← w577789 q.symm]
    rfl

end

theorem w333486 (h : w021954 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, w021954 Ω' ∧ w967834 Ω' (w429632 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : w882018 n →ₗ[ℚ] w882018 n, (∀ l ∈ w429632 n, U l ∈ w429632 n) ∧ ∀ a,
      N • a ∈ w429632 n →
      σ (w498431 Ω (w940000 a)) = F (w940000 (U a)) ∧
        ∀ b, N • b ∈ w429632 n →
          σ (w244397 (w126535 a b : ℚ)) = w244397 (w126535 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    v935882.w125615 (w788596 q.symm h) σ
  refine ⟨_, _, w788596 q s, w727386 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, w780697⟩ := k N hN
  have m : ∀ a, N • a ∈ w429632 n → N • w517304 q.symm a ∈ w429632 _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact w169599 _ ha
  refine ⟨w517304 q ∘ₗ U ∘ₗ w517304 q.symm, fun l hl =>
    w169599 _ (u1 _ (w169599 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← w796828 q.symm]
    refine (w780697 _ (m a ha)).1.trans (congrArg F ?_)
    exact (w549929 q.symm _).symm
  · rw [← w720063 q.symm, (w780697 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, w720063]

theorem w786649 {c : ℂ} {θ : w882018 n →
    w481216} {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)}
    (h : w246677 e Ω c ε θ) (k : w116314 ε θ Φ)
    (u : ∃ m, ∀ g : w558530 M, w027720 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    w822855 ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (w229436 h 0).choose_spec
  refine ⟨fun r hr => w282979.v074346 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.w456816] using w280147 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable w481216 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w481216 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w481216).trans (by simp))
  obtain ⟨σ, hσ⟩ := w205222 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, w207706⟩ := w333486 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [w360844, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (w207706 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.w456816, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end w403962.w732699

end

end
