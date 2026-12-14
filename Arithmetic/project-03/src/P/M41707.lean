import P.M38224
import P.M57733
import P.M43246
import P.M23913
import P.M83603
import P.M35184
import P.M79941
import P.M60010

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : w870640}
  {e : w340002 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open CategoryTheory AlgebraicGeometry Limits v790910 MonoidalCategory CartesianMonoidalCategory MonObj in
theorem w644494 {F k G J : Type} [Field F] [Field k] [IsAlgClosed k] [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : w418758 x) (ρ : w217432.v050344 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : Sub (RingHom.id k) x) :
    ∃ (A : w589644 F) (c : v209447 A.X J) (Θ : v790910.w300491 A i ≃+ G), ∀ P, c.w588642 P.v207258 (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → w217432.v050344 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have w942729 : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have w136914 : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := w942729 (f g.symm) a
    obtain ⟨v, -, w573381⟩ := w942729 (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← w573381]
    exact (g.apply_symm_apply _).symm.trans this
  have w743629 : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := w942729 (f g) (ρ (f g.symm) a)
      rwa [w136914] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ := w639406 (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := w028008 X X
  obtain ⟨_, _⟩ := w028008 (X ⊗ X) X
  have w544947 : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      w329431 ((·.left) '' (Set.univ : Set (spec i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact v896483 _ T
  have w997294 := w755494 (k := F) law fun g a => ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact w743629 g a.1
    · exact w743629 g a.2, by
    simpa only [← map_sub] using (w743629 g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := v134199 c (w544947 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (w791496 h₁ ![fst X X, snd X X] w997294 P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := w942729 (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ := v209447.w588642.v478784 c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := w983646 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => v849161 (w544947 X) fun P _ => e P) fun f g e => v849161 (w544947 _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem w526881 {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : w457959 (RingHom.id ℂ) Λ X) :
    ∃ (A : w589644 ℂ) (c : v209447 A.X J) (u : E →+ v790910.w300491 A (RingHom.id ℂ)), Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.w588642 (u z).v207258 (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ := w644494 (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.v417229 hy fun p d hp k => H p fun a c =>
        (w607291 hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, w456038⟩, b, d, w475049⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.w403806 ⟨_, c, w456038⟩ ⟨_, d, w475049⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, w042049⟩ := h.w727006 (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := w042049 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.smul.2 ⟨Units.mk0 d d0, e⟩

theorem w764513 (h : w421579 Ω) (k : ∀ a, w443008 Ω a ∈ Λ ↔ a ∈ w433119 g) : v885827 Λ := by
  obtain ⟨P, hP⟩ := h.w867373
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := w407663.w803498.1 ((k a).1 hz)
    have e' : ‖w502884 l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (w407663.w803498.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [w502884, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [w502884, Pi.single_apply]⟩

open CategoryTheory in
theorem w969347 (h : w421579 Ω) (σ : RingAut ℂ) : ∃ Λ G, w217210 Ω σ Λ (w433119 g) G := by
  obtain ⟨Λ, k, w420966⟩ := w532184 h
  obtain ⟨A, c, u₀, u1, rfl, w991243⟩ := w526881 w420966
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨n, ⟨C⟩⟩ := v790910.w505485.w487607 A
  obtain ⟨u, hu, w456038, w475049, w303567⟩ := v790910.w505485.w981535 C (σ : ℂ →+* ℂ)
  let m := v790910.w300491.map A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := v790910.w350878 A _ rfl
  have w066881 : Function.Surjective m := fun Q =>
    ⟨v790910.w300491.map A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q, v790910.w300491.ext (by
      change v790910.w756521 _ ≫ v790910.w756521 _ ≫ Q.v207258 = Q.v207258
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (v790910.w043384.w080844 hu w456038 w475049 two_ne_zero).2
    have b := (v790910.w043384.w080844 (u := m.comp u₀) (w066881.comp u1) (km ▸ (w764513 h k).1)
      (km ▸ (w764513 h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : V (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨w456038, w475049⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((w066881.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.w360555 (u x).v207258
  refine ⟨fun z b => v790910.ev (u z).v207258 (c.U j) (c.t j b), ?_⟩
  filter_upwards [(w303567 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (w303567 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).v207258 = v790910.w756521 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).v207258 := congrArg v790910.w300491.v207258 e
  have := (e' ▸ (w991243 (P a)).map c (σ : ℂ →+* ℂ)).w667821 c j
  rw [h.w176660, ← hP]
  generalize ex _ = t
  refine ⟨σ t * σ (w619250 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end w892023.J
