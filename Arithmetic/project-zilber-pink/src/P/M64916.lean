import P.M38515
import P.M57893
import P.M18852

set_option autoImplicit false
noncomputable section
namespace w175273.v568754
open Matrix Complex w581521 w581521.L Set
open v805736.w446365 (w844588 v748001)
open w810138.F (v609327)

variable {n : ℕ} {D : w194980 n} {μ₀ μ s : w295602 n ℂ} {Γ Λ : Subgroup (w473129 n)} {γ : w473129 n} {W : Set (w295602 n ℂ)} {U : w508236 n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : w148367 n} {g : w427199 n R}
theorem w600122 (x : w295602 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem w045393 (g : w427199 n R) (x : w295602 n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem w430027 (i : Function.Injective φ) (h : w954675 L (g.map φ)) : w954675 L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, w600122, w045393]; exact h _)
theorem w501362 (h : w954675 L g) : w954675 L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ w447472 L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ w447472 L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, w600122, w045393] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev w509195 : Prop := w323984 D μ₀ (w656176 ℝ γ)
def ac (γ : w473129 n) (μ : w295602 n ℂ) : w295602 n ℂ := w656176 ℂ γ *ᵥ μ
theorem w431701 (γ : w473129 n) : (w656176 ℝ γ).map ofReal = w656176 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem w452023 (γ δ : w473129 n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, w283727, ← mulVec_mulVec]; rfl
theorem w133153 (μ : w295602 n ℂ) : ac 1 μ = μ := by rw [ac, w533388, one_mulVec]
theorem w983805 (γ : w473129 n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← w452023, inv_mul_cancel, w133153]
theorem w030104 (x y : w295602 n ℚ) : ad D.L ℂ (v508012 ℂ x) *ᵥ v508012 ℂ y = v508012 ℂ (ad D.L ℚ x *ᵥ y) :=
  ((w045393 (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (w600122 _ x))).symm
theorem w062741 (x : w295602 n ℚ) : w656176 ℂ γ *ᵥ v508012 ℂ x = v508012 ℂ (w656176 ℚ γ *ᵥ x) :=
  ((w045393 (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem w262235 (u : s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))) : s ∈ w779923 D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (v508012 ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (w030104 D.w x).trans ((congrArg (v508012 ℂ) (D.low m)).trans (funext fun i => by simp [v508012]))) u :)
namespace w509195
variable (h : w509195 D μ₀ γ)
include h
theorem v080706 (R : Type) [CommRing R] : w954675 D.L (w656176 R γ) := w501362 (Int.castRingHom R) (w430027 (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem w373349 : ac γ '' v202846 D μ₀ = v202846 D μ₀ := by have := h.2.2.2; rwa [w431701] at this
theorem v509008 (u : μ ∈ v202846 D μ₀) : ac γ μ ∈ v202846 D μ₀ := h.w373349.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ v202846 D μ₀) : ac γ⁻¹ μ ∈ v202846 D μ₀ := by obtain ⟨x, v, rfl⟩ := h.w373349.ge u; rwa [w983805]
theorem v062926 (u : s ∈ w779923 D.L D.w ℂ 2) : w656176 ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : w427199 n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (w656176 ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← w431701, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← w108612, show v337716 (v508012 ℝ D.w) = v508012 ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem v885041 (u : s ∈ w779923 D.L D.w ℂ 2) : w656176 ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * w656176 ℂ γ := by
  rw [mul_add, add_mul, h.v080706 ℂ s, h.v062926 u, mul_one, one_mul]
theorem v099498 {B} (f : w012146 D μ₀ μ B) : w012146 D μ₀ (ac γ⁻¹ μ) ((w656176 ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((w656176 ℂ γ)ᵀ * of B) = -((w656176 ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.v080706 ℂ, show w656176 ℂ γ *ᵥ _ = μ from w983805 γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (w656176 ℂ γ) ▸ isUnit_det_of_right_inverse (w619373 γ).1)).trans f.2.2⟩
theorem w382262 (m : ∀ a, w323984 D μ₀ a → w323984 D μ₀ (a * w656176 ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ w382262 D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ w175273.w382262 D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : w427199 n ℂ) (B : w196953 D μ₀), (w656176 ℂ γ)ᵀ * of (gᵀ * of B :) = (g * w656176 ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((w656176 ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.v099498 v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (w293545 D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.v099498 v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.v099498 v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.v099498 v))
    rw [← w283727, show t * γ = γ * (γ⁻¹ * t * γ) by group, w283727, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.v099498 v))
    rw [← h.v885041 u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * w656176 ℝ γ).map ofReal = b.map ofReal * (w656176 ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), w431701, ← e] at this
end w509195
theorem w514360 {ι : Type} {k χ} (t : Finset ι) {f : ι → w196953 D μ₀ → ℂ} (h : ∀ i ∈ t, w232148 D μ₀ Γ k χ (f i)) :
    w232148 D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem w242371 {F F'} (u : F ∈ w382262 D μ₀ Γ) (u' : F' ∈ w382262 D μ₀ Γ) : F * F' ∈ w382262 D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨w514360 _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show v508012 ℂ (p.1 + p.2) = v508012 ℂ p.1 + v508012 ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, w228282.w221971, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def w032288 : Prop := ∀ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem v048702 (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [w611040, add_zero, mul_one]; rfl⟩
theorem w056879 (μ) : Eqv D Γ μ μ := by have := v048702 (D := D) Γ.one_mem μ; rwa [w133153] at this
theorem w880645 : W ⊆ v609327 ac Γ W := fun x m => ⟨1, one_mem _, x, m, (w133153 x).symm⟩
theorem w576559 (h : w032288 D W) : w228282.v954721 (Eqv D Γ) W = v609327 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ v048702 c x⟩⟩
theorem w004102 (h : w228282.v954721 (Eqv D Γ) W = W) : w032288 D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from w533388, one_mul]⟩
theorem w415444 : v609327 (fun γ : Γ => ac γ.1) ⊤ W = v609327 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem w182079 (l : Λ ≤ Γ) : v609327 ac Γ (v609327 ac Λ W) = v609327 ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (w452023 _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, w880645 m, e⟩
variable (D U) in
def w329807 : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem w459572 (h : w509195 D μ₀ γ) (u : w329807 D U) : ∃ U', w329807 D U' ∧ ac γ '' v232593 D μ₀ U = v232593 D μ₀ U' := by
  have e : w228282.w534672 ℂ (U.map (w656176 ℚ γ).mulVecLin : Set (w295602 n ℚ)) = (w228282.w534672 ℂ (U : Set (w295602 n ℚ))).map (w656176 ℂ γ).mulVecLin := by
    rw [w228282.w534672, w228282.w534672, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (w062741 x).symm)
  refine ⟨U.map (w656176 ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((w062741 x).symm.trans (h.v062926 (w262235 (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.v080706 ℚ).w059037 x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.v509008 m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨w983805 γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem w361913 : Countable (w508236 n) := Function.Surjective.countable
  (f := fun s : Finset (w295602 n ℚ) => Submodule.span ℚ (s : Set (w295602 n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : w781405) (w603763 : w594480) (p : μ₀ ∈ w715738 D)
include aut p
theorem w667388 (u : w329807 D U) : w032288 D (v232593 D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (w262235 c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (w228282.w534672 ℂ (U : Set (w295602 n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (v508012 ℂ y) ∘ₗ w447472 D.L ℂ)
    (w228282.w534672 ℂ (U : Set (w295602 n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (w030104 z y).symm⟩⟩
theorem w267783 {S} : w733592 D μ₀ Γ S ↔ ∃ U, w329807 D U ∧ (v232593 D μ₀ U).Nonempty ∧ S = v609327 ac Γ (v232593 D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [w576559 (w667388 aut p u)])
include w603763
theorem v738330 (a : v724242 D μ₀ Γ) (b : v724242 D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, w509195 D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    v748001 (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (v202846 D μ₀) (w382262 D μ₀ Λ) (w382262 D μ₀ Γ) := by
  classical
  have cl := (w603763 _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨w133153 x, fun γ _ => ⟨w509195.v509008 (a.1 _ γ.2) u, fun δ _ => w452023 _ _ x⟩⟩, ?_, w844588.2 ⟨empty_subset _, fun x u _ =>
    ((w603763 _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      w844588.2 ⟨union_subset (w844588.1 y).1 (w844588.1 z).1, fun x u n =>
        let ⟨_, w747348, w583709, w462446⟩ := (w844588.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, w915672⟩ := (w844588.1 z).2 x u fun v => n (.inr v)
        ⟨_, w242371 w747348 c1, mul_ne_zero w583709 c2, fun σ v => mul_eq_zero.2 (v.imp (w462446 σ) (w915672 σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, v048702 c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : w509195 D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := w844588.1 h
    refine w844588.2 ⟨forall_mem_image.2 fun x u => g.v509008 (h1 u), fun x u n => ?_⟩
    obtain ⟨f, w747348, w583709, w462446⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, w983805 γ.1⁻¹ x⟩
    exact ⟨_, g.w382262 (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) w747348, w583709, forall_mem_image.2 fun y v =>
      (congrArg f (w983805 _ y)).trans (w462446 y v)⟩
  · rw [(w603763 _ D μ₀ p Γ a).1, cl, w415444, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (w576559 (w004102 e.1)).trans e.2⟩
    have u := w004102 e
    rw [w576559 u] at e ⊢
    exact ⟨Subset.antisymm (w880645.trans ((w182079 l).trans e).le) w880645, e⟩
theorem fin (n1 : w810138.F.w966260) (w570428 : w810138.F.v461021) (w705934 : w810138.F.w537396) (sp : w998125) {Γ₀ N} (a₀ : v724242 D μ₀ Γ₀) (a : v724242 D μ₀ Γ)
    (n0 : w810138.F.w937705 (v202846 D μ₀) (w382262 D μ₀ Γ₀)) (w586492 : v805736.w446365.v893965 (v202846 D μ₀) (w382262 D μ₀ Γ₀))
    (o : w810138.F.w485932 (v202846 D μ₀) (w382262 D μ₀ Γ₀) (w733592 D μ₀ Γ₀))
    (d : IsGreatest (w810138.F.v043199 (v202846 D μ₀) (w382262 D μ₀ Γ₀) (v202846 D μ₀)) N) :
    w228282.w924622 (v202846 D μ₀) (w382262 D μ₀ Γ) (w733592 D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := v738330 aut w603763 p a₀ b (l.trans inf_le_right) nm
  have c' := v738330 aut w603763 p a b (l.trans inf_le_left) nm
  have no := c.w318652 n0.wf n0.bdd
  have mv : ∀ {G}, v724242 D μ₀ G → ∀ S, w733592 D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), w733592 D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (w267783 aut p).1 h
    obtain ⟨U', u', e⟩ := w459572 (g.1 _ γ.2) u
    refine (w267783 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [w452023, w983805, w452023]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← w452023]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', w733592 D μ₀ G S' ↔ ∃ S, w733592 D μ₀ Λ S ∧ S' = v609327 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [w267783 aut p, w415444]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (w182079 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, w182079 l]⟩⟩
  have := w361913 (n := n)
  have w624511 := v805736.w446365.v540313 (c.gen n1 no w586492) ((countable_range fun U => w228282.v954721 (Eqv D Λ) (v232593 D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | w329807 D U ∧ x ∈ w228282.w534672 ℂ (U : Set (w295602 n ℚ))}
    have m : x ∈ v232593 D μ₀ (sInf 𝒰) := ⟨u, w395428.2 fun φ => Submodule.mem_sInf.2 fun U h => w395428.1 h.2 φ⟩
    refine ⟨_, ⟨(w267783 aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, w880645 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (w267783 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := w459572 (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (w452023 _ _ z).symm⟩
  obtain ⟨w087246, -, w358612, w862949, w343697⟩ := w705934 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (w733592 D μ₀ Γ) no c'.act c'.w590779 c'.cl (mv a)
    (up (l.trans inf_le_left)) w624511
  have op := w343697 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) w624511 o)
  have hl := fun W h => (((w603763 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) Y → x ∈ Y → w228282.v954721 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [v805736.w446365.w221617 c.cl n1 no c.act c.w590779 (v805736.w446365.w212374 c.act subset_rfl), ← w358612] at d
  refine ⟨⟨fun x u => ⟨w844588.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, v048702 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, w056879 x⟩).imp (k y) (k z)⟩, hl, w862949.1, d, w862949.2⟩, op, w570428 _ _ _ _ w087246 w862949 op⟩
  obtain ⟨F, f1, f2, w207706⟩ := (w603763 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ w207706 x rfl⟩ m).2 F rfl⟩

end w175273.v568754
