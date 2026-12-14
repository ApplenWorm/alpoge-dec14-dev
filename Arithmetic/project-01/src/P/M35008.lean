import P.M53693
import P.M10951

namespace w892023

open w217432 w123946 w242173.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : w870640} [NumberField M]
  {E : ℚ → w340002} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w123946.w829584 n)} {θ' : w811617 n' → w340002}
  {Φ' : v419327 M →* AddMonoid.End (w811617 n' ⧸ w123946.w829584 n')} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def w550436 (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] w811617 n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def w877286 : w811617 n →ₗ[ℚ] V n := (AddMonoidHom.mk' v382633 w715514).toRatLinearMap

omit [Fintype n] in
theorem w984136 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : w811617 n) : w550436 l (t • v382633 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [w550436, v382633, this]

omit [Fintype n] in
theorem w368587 {x y : V n} (h : ∀ l, w550436 l x = w550436 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem w363929 : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (w811617 n)),
    (∀ i, v382633 (b' i) = b i) ∧ ∀ a ∈ w123946.w829584 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [v382633, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := w663529.w230604.1 ha
    rcases i with i | i <;> simp

theorem w105871 {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • v382633 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := w363929 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem w126361 (φ : w811617 n →ₗ[ℚ] w811617 n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (v382633 a) = v382633 (φ a)) ∧
    ∀ l x, w550436 l (φ' x) = φ (w550436 l x) := by
  obtain ⟨b, b', e, -⟩ := w363929 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => v382633 (φ (b' i))) (v382633 a) = v382633 (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => v382633 (φ (b' i))).restrictScalars ℚ).comp w877286)
    (f₂ := w877286.comp φ) fun i => by
      change b.constr ℝ _ (v382633 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => w105871 (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, w984136, w984136, map_smul]

end

structure w704419 (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → w811617 n →ₗ[ℚ] w811617 n) : Prop where
  p : ∀ a, P a = w443008 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = w550436 l (J (v382633 a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem w139339 (h : w421579 Ω) : ∃ P J j, w704419 Ω P J j := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨J, w630743, w367541, w030712⟩ := w488116 h
  rw [← hP] at w630743
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [w630743, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [w630743, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => w550436 l ∘ₗ J'.restrictScalars ℚ ∘ₗ w877286, congrFun hP, w630743,
    fun _ _ => rfl, fun a b => (w367541 a b).2, w030712⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → w811617 n →ₗ[ℚ] w811617 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → w811617 n' →ₗ[ℚ] w811617 n'}

theorem w704419.v957874 (h : w704419 Ω P J j) (h' : w704419 Ω' P' J' j') {φ : w811617 n →ₗ[ℚ] w811617 n'} :
    w270328 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := w126361 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := w105871 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := w105871 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (w368587 fun l => by rw [q, ← h.j, k, h'.j, p])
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

end w892023
