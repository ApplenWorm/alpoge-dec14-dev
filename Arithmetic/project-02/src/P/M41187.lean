import Mathlib.Algebra.Module.StablyFree.Basic
import P.M65550
import P.M55407

section

section
open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def w967834 (Ω : Matrix n n ℂ) (L : AddSubgroup (w882018 n)) (F : w340506 n → ℂ) :
    Prop :=
  w547856 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    w360844 1 (w940000 b) F = ε • F

structure w822855 {M : w982096} (E : ℚ → w456366) (θ : w882018 n →
    w456366) (Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)) :
    Prop where
  w178655 : ∀ r, 2 ≤ r → w282979 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w765458 E θ g.1 N U ∧ ∀ a : w882018 n,
    N • a ∈ w429632 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w456366, ∀ g : w558530 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  w420516 : ∃ m, ∀ g : w558530 M, w027720 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  w040329 : ∀ e : w456366 →+* ℂ, ∃ Ω F, w021954 Ω ∧ w967834 Ω (w429632 n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : w882018 n →ₗ[ℚ] w882018 n,
    (∀ l ∈ w429632 n, U l ∈ w429632 n) ∧ ∀ a, N • a ∈ w429632 n →
      e (θ a) = F (w940000 (U a)) ∧
      ∀ b, N • b ∈ w429632 n →
        e (E (w126535 a b)) = w244397 (w126535 (U a) (U b))

structure w246677 (e : w456366 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    w456366) (θ : w882018 n → w456366) : Prop where
  sg : w021954 Ω
  ex : ∀ t, e (E t) = w244397 t
  w456816 : ∀ a, w498431 Ω (w940000 a) = c * e (θ a)

end w403962.w732699

end

namespace w403962.w732699

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def w876888 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : w882018 n → w882018 n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, w635763 Ω' (w940000 (φ a)) = N *ᵥ w635763 Ω
    (w940000 a)

end

end w403962.w732699

section
open w403962.v227629
namespace w403962.w732699

open Matrix
open NumberField

structure w116314 {n : Type} [Fintype n] [DecidableEq n] {M : w982096} (E : ℚ →
    w456366) (θ : w882018 n → w456366)
    (Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w765458 E θ g.1 N U ∧ ∀ a : w882018 n,
    N • a ∈ w429632 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w456366, ∀ g : w558530 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure w250265 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → w882018 n →ₗ[ℚ] w882018 n') (N : ℕ) : Prop where
  lin : ∀ i, w876888 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, w126535 (φ i a) (φ i b) = w126535 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ w429632 n, N • φ i a ∈ w429632 n'

end w403962.w732699

end

end

section

section
open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w982096} [NumberField M] {E : ℚ →
    w456366} {θ : w882018 n → w456366}
  {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w882018 n)} {R : Finset (w882018 n)} {F : w340506 n → ℂ}
section
open Complex

theorem w727597 (h : w021954 Ω) :
    ∃ J : w340506 n → w340506 n, (∀ a, w635763 Ω (J a) = Complex.I • w635763 Ω a) ∧
    (∀ a b, w040172 (J a) (J b) = w040172 a b ∧
      w040172 (J a) b = w040172 (J b) a) ∧
      ∀ a ≠ 0, 0 < w040172 (J a) a := by
  obtain ⟨E, hE⟩ := h.w643088
  choose J w513829 using fun a => E.surjective (Complex.I • w635763 Ω a)
  rw [hE] at w513829
  have d := w062911 h.1
  have im : ∀ a b : w340506 n,
    (w903786 a.1 ⬝ᵥ w635763 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [w436402, ← w436713]
    simp [w635763, w903786]
  refine ⟨J, w513829, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [w513829, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (w040172 (J a) (J b) : ℂ) = w040172 a b + Complex.I *
      (w040172 (J a) b - w040172 (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (w903786 b.1 ⬝ᵥ w635763 Ω a - w903786 a.1 ⬝ᵥ w635763 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [w513829, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (w513829 a)).symm
    simpa [w635763, a1, a2, w903786, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def w104173 (T : w340506 n → w340506 n) : Matrix n n ℂ :=
  (Matrix.of fun j => w635763 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def w737433 (T : w340506 n → w340506 n) : Matrix n n ℂ :=
  (Matrix.of fun j => w635763 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem w314590 {T : w340506 n →ₗ[ℝ] w340506 n} (hs : ∀ a b,
    w040172 (T a) (T b) = w040172 a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [w040172, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem w243466 (h : w021954 Ω)
    {T₀ : w340506 n →ₗ[ℝ] w340506 n} (k : ∀ a b,
    w040172 (T₀ a) (T₀ b) = w040172 a b) :
    (w737433 Ω T₀).det ≠ 0 ∧
      w021954 ((w737433 Ω T₀)⁻¹ * w104173 Ω T₀) ∧
      ∀ a, w635763 Ω (T₀ a) = w737433 Ω T₀ *ᵥ w635763
        ((w737433 Ω T₀)⁻¹ * w104173 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : w340506 n ≃ₗ[ℝ] w340506 n, T₀ = T :=
    ⟨.ofBijective T₀ (w314590 k), rfl⟩
  replace k : ∀ a b, w040172 (T a) (T b) = w040172 a b := k
  obtain ⟨J, w630743, w367541, w030712⟩ := w727597 h
  obtain ⟨E, hE⟩ := h.w643088
  let φ := T.trans E.toLinearEquiv
  have w953518 : ∀ a, φ a = w635763 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [w953518, w953518, T.apply_symm_apply, w630743]
  have k' : ∀ a b, w040172 (T.symm a) b = w040172 a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have w475049 : ∀ a b, w040172 (K a) (K b) = w040172 a b ∧
    w040172 (K a) b = w040172 (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (w367541 _ _).1, k], by rw [k', k', (w367541 _ _).2]⟩
  have w303567 : ∀ a ≠ 0, 0 < w040172 (K a) a := fun a ha => k' _ _ ▸ w030712 _ (by simpa using ha)
  have e : ∀ a : w340506 n,
    φ a = w104173 Ω T.toLinearMap *ᵥ w903786 a.1 + w737433 Ω
    T.toLinearMap *ᵥ w903786 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [w953518]
      ext i
      simp [w104173, w737433, mulVec, dotProduct, w903786, mul_comm]
  generalize w104173 Ω T.toLinearMap = A, w737433 Ω T.toLinearMap = N at e ⊢
  have c0 : w903786 (0 : n → ℝ) = 0 := w433723
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = w903786 (fun i => (v i).re) + Complex.I • w903786 fun i =>
        (v i).im := by
        ext i
        simp [w903786, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have w253539 : ((0, y) : w340506 n) = 0 := by_contra fun m => (w303567 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [w040172])
      obtain rfl : y = 0 := congrArg Prod.snd w253539
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ w635763 (N⁻¹ * A) a = φ a := fun a => by
    rw [w635763, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [w635763, w903786, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := w475049 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [w040172, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (w953518 a).symm.trans (p a).symm⟩
  have := w303567 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [w040172] using this

end

omit [Fintype n] [DecidableEq n] in
theorem w146870 (a b : w882018 n) :
    w940000 (a + b) = w940000 a + w940000 b := by ext <;> simp [w940000]

omit [DecidableEq n] in
theorem w333700 (a b : w882018 n) :
    w040172 (w940000 a) (w940000 b) = w126535 a b := by
      simp [w040172, w126535, w940000, dotProduct]

theorem w985038 : DenseRange (w940000 : w882018 n → w340506 n) :=
  w573691.mono fun _ => w877994

theorem w209164 {T : w882018 n ≃ₗ[ℚ] w882018 n} (h : ∀ a b,
    w126535 (T a) (T b) = w126535 a b) :
    ∃ T' : w340506 n →L[ℝ] w340506 n, (∀ a, T' (w940000 a) = w940000 (T a)) ∧ ∀ a b,
      w040172 (T' a) (T' b) = w040172 a b := by
  let r : w882018 n →ₗ[ℚ] w340506 n :=
    (AddMonoidHom.mk' w940000 w146870).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => w940000 (T (b' i)))
  have e : ∀ a, T' (w940000 a) = w940000 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : w940000 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [w940000, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (w940000 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => w985038.induction_on₂ (p := fun x y =>
    w040172 (T' x) (T' y) = w040172 x y)
    (isClosed_eq (by unfold w040172; fun_prop) (by
      unfold w040172; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, w333700, w333700, h]

end w403962.w732699

end

section
open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : w982096} [NumberField M]
  {E : ℚ → w456366} {θ : w882018 n → w456366} {Φ : w558530 M →* AddMonoid.End
    (w882018 n ⧸ w429632 n)} {θ' : w882018 n' → w456366}
  {Φ' : w558530 M →* AddMonoid.End (w882018 n' ⧸ w429632 n')} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def w061793 (l : ℝ →ₗ[ℚ] ℚ) : w340506 n →ₗ[ℚ] w882018 n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def w164141 : w882018 n →ₗ[ℚ] w340506 n :=
  (AddMonoidHom.mk' w940000 w146870).toRatLinearMap

omit [Fintype n] in
theorem w328284 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : w882018 n) :
    w061793 l (t • w940000 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [w061793, w940000, this]

omit [Fintype n] in
theorem w650622 {x y : w340506 n} (h : ∀ l,
    w061793 l x = w061793 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem w303907 :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (w340506 n)) (b' : Module.Basis (n ⊕ n) ℚ (w882018 n)),
    (∀ i, w940000 (b' i) = b i) ∧ ∀ a ∈ w429632 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [w940000, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := w869103.1 ha
    rcases i with i | i <;> simp

theorem w724999 {p : w340506 n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • w940000 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := w303907 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem w533989 (φ : w882018 n →ₗ[ℚ] w882018 n') :
    ∃ φ' : w340506 n →ₗ[ℝ] w340506 n', (∀ a, φ' (w940000 a) = w940000 (φ a)) ∧
    ∀ l x, w061793 l (φ' x) = φ (w061793 l x) := by
  obtain ⟨b, b', e, -⟩ := w303907 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => w940000 (φ (b' i))) (w940000 a) = w940000
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => w940000 (φ (b' i))).restrictScalars ℚ).comp w164141)
    (f₂ := w164141.comp φ) fun i => by
      change b.constr ℝ _ (w940000 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => w724999 (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, w328284, w328284, map_smul]

end

structure w539568 (Ω : Matrix n n ℂ) (P : w340506 n ≃ₗ[ℝ] (n →
    ℂ)) (J : w340506 n →ₗ[ℝ] w340506 n)
    (j : (ℝ →ₗ[ℚ] ℚ) → w882018 n →ₗ[ℚ] w882018 n) : Prop where
  p : ∀ a, P a = w635763 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = w061793 l (J (w940000 a))
  adj : ∀ a b, w040172 (J a) b = w040172 (J b) a
  pos : ∀ a ≠ 0, 0 < w040172 (J a) a

theorem w176797 (h : w021954 Ω) :
    ∃ P J j, w539568 Ω P J j := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨J, w630743, w367541, w030712⟩ := w727597 h
  rw [← hP] at w630743
  let J' : w340506 n →ₗ[ℝ] w340506 n :=
    ⟨⟨J, fun a b => P.injective (by simp only [w630743, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [w630743, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    w061793 l ∘ₗ J'.restrictScalars ℚ ∘ₗ w164141, congrFun hP, w630743,
    fun _ _ => rfl, fun a b => (w367541 a b).2, w030712⟩

variable {P : w340506 n ≃ₗ[ℝ] (n → ℂ)} {J : w340506 n →ₗ[ℝ] w340506 n} {j : (ℝ →ₗ[ℚ] ℚ) →
    w882018 n →ₗ[ℚ] w882018 n}
  {P' : w340506 n' ≃ₗ[ℝ] (n' → ℂ)} {J' : w340506 n' →ₗ[ℝ] w340506 n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    w882018 n' →ₗ[ℚ] w882018 n'}

theorem w539568.w031349 (h : w539568 Ω P J j)
    (h' : w539568 Ω' P' J' j') {φ : w882018 n →ₗ[ℚ] w882018 n'} :
    w876888 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := w533989 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := w724999 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := w724999 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (w650622 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end w403962.w732699

end

end
