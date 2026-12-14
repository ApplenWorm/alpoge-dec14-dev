module

public import P.M41277

@[expose] public section

namespace w920300

open scoped Classical

open Module

namespace w868680

theorem w325268 {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (T : (ι → W) →ₗ[ℂ] ι → W) :
    LinearMap.trace ℂ (ι → W) T =
      ∑ i, LinearMap.trace ℂ W
        (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => W) i) := by
  have hT : T = ∑ i, LinearMap.single ℂ (fun _ : ι => W) i ∘ₗ (LinearMap.proj i ∘ₗ T) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem w774656 {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hT : ∀ x ∈ S, T x ∈ S)
    (P : M →ₗ[ℂ] M) (hP : ∀ x, P x ∈ S) (w572634 : ∀ x ∈ S, P x = x) :
    LinearMap.trace ℂ S (T.restrict hT) = LinearMap.trace ℂ M (T ∘ₗ P) := by
  have h1 : T.restrict hT = P.codRestrict S hP ∘ₗ (T ∘ₗ S.subtype) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp [w572634 _ (hT x x.2)]
  rw [h1, LinearMap.trace_comp_comm']
  congr 1

theorem w356912 {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (a : G)
    (F : H → ℂ) :
    (∑ h : H, if (h : G) = a then F h else 0) = if ha : a ∈ H then F ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h w713276
      rw [if_neg]
      exact fun e => w713276 (Subtype.ext e)
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    rintro rfl
    exact ha h.2

theorem w255196 {G : Type*} [Group G] (h y g : G) :
    h⁻¹ * (y⁻¹ * g) = y⁻¹ ↔ h = y⁻¹ * g * y := by
  constructor
  · intro e
    calc h = h * y⁻¹ * y := by group
      _ = h * (h⁻¹ * (y⁻¹ * g)) * y := by rw [e]
      _ = y⁻¹ * g * y := by group
  · rintro rfl
    group

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)

def w182673 : Submodule ℂ (G → W) where
  carrier := {f | ∀ (h : H) (x : G), f (h * x) = τ h (f x)}
  add_mem' := by
    intro f g hf hg h x
    simp [hf h x, hg h x]
  zero_mem' := by
    intro h x
    simp
  smul_mem' := by
    intro c f hf h x
    simp [hf h x]

def w342597 (g : G) : (G → W) →ₗ[ℂ] G → W where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def v588094 : (G → W) →ₗ[ℂ] G → W where
  toFun f x := (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ (f (h * x))
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext x
    simp [Finset.smul_sum, smul_comm c]

theorem w717875 {f : G → W} :
    f ∈ w182673 H τ ↔ ∀ (h : H) (x : G), f (h * x) = τ h (f x) := Iff.rfl

theorem w315994 (f : G → W) : v588094 H τ f ∈ w182673 H τ := by
  refine (w717875 H τ).2 fun k x => ?_
  simp only [v588094, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc, map_mul]

theorem w903431 {f : G → W} (hf : f ∈ w182673 H τ) : v588094 H τ f = f := by
  funext x
  have hτ : ∀ h : H, τ h⁻¹ (f (h * x)) = f x := fun h => by
    rw [(w717875 H τ).1 hf h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [v588094, LinearMap.coe_mk, AddHom.coe_mk, hτ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

theorem w594489 (g : G) :
    ∀ f ∈ w182673 H τ, w342597 (W := W) g f ∈ w182673 H τ := by
  intro f hf
  refine (w717875 H τ).2 fun h x => ?_
  show f (h * x * g) = τ h (f (x * g))
  rw [mul_assoc]
  exact (w717875 H τ).1 hf h (x * g)

noncomputable def w410063 : Representation ℂ G (w182673 H τ) where
  toFun g := (w342597 (W := W) g).restrict (w594489 H τ g)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

theorem w955619 (g x : G) :
    LinearMap.proj x ∘ₗ (w342597 g ∘ₗ v588094 H τ) ∘ₗ LinearMap.single ℂ (fun _ : G => W) x =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, if (h : G) * (x * g) = x then τ h⁻¹ else 0 := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.smul_apply, LinearMap.sum_apply]
  show (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ ((Pi.single x w : G → W) (h * (x * g))) = _
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem w309825 [FiniteDimensional ℂ W] (g : G) :
    (w410063 H τ).character g = w376962 H τ.character g := by
  show LinearMap.trace ℂ _ ((w342597 (W := W) g).restrict (w594489 H τ g)) = _
  rw [w774656 _ _ _ (v588094 H τ) (w315994 H τ)
    (fun f hf => w903431 H τ hf), w325268]
  simp only [w955619, map_smul, map_sum, apply_ite (LinearMap.trace ℂ W), map_zero,
    smul_eq_mul]
  rw [w376962, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv, Subgroup.coe_inv, w255196]
  exact w356912 H _ (fun h => τ.character h)

theorem w286359 {f : w182673 H τ} (hf : f ∈ (w410063 H τ).invariants)
    (x g : G) : f.1 (x * g) = f.1 x := by
  have := congrArg (fun u : w182673 H τ => u.1 x) ((Representation.mem_invariants _ f).1 hf g)
  exact this

noncomputable def w673733 : (w410063 H τ).invariants ≃ₗ[ℂ] τ.invariants where
  toFun f := ⟨f.1.1 1, (Representation.mem_invariants _ _).2 fun h => by
    rw [← (w717875 H τ).1 f.1.2 h 1, mul_one]
    simpa using w286359 H τ f.2 1 h⟩
  invFun w := ⟨⟨fun _ => w.1, (w717875 H τ).2 fun h _ =>
      ((Representation.mem_invariants _ _).1 w.2 h).symm⟩,
    (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => by
    show f.1.1 1 = f.1.1 x
    simpa using (w286359 H τ f.2 1 x).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end w868680

theorem w633951 : w361007 := by
  intro G _ _ H W _ _ _ τ
  exact ⟨w868680.w182673 H τ, inferInstance, inferInstance, inferInstance,
    w868680.w410063 H τ, w868680.w309825 H τ,
    LinearEquiv.finrank_eq (w868680.w673733 H τ)⟩

end w920300
