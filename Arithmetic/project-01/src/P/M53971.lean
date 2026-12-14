module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra w687479 F] [Algebra w687479 E]
  [Algebra w687479 Ω] [Algebra w687479 Ω']

private theorem w671453 {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} : v873174 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent w687479 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem w334878 {F' E' : Type} [Field F'] [Field E'] [Algebra w687479 F'] [Algebra w687479 E']
    {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} (h : v873174 a b) (k : F' →ₐ[w687479] F) (k' : E' →ₐ[w687479] E) :
    v873174 (a.comp k) (b.comp k') := by
  refine w671453.2 fun n x hx y e i => ?_
  have := w671453.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem v569827 {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} (l : Ω →ₐ[w687479] Ω')
    (h : v873174 (l.comp a) (l.comp b)) : v873174 a b :=
  w671453.2 fun n x hx y e => w671453.1 h n x hx y (by simpa using congrArg l e)

private theorem w058976 [Algebra w687479 ℂ] {ev : Bool → E →ₐ[w687479] ℂ}
    (h : v754733 (E := fun _ => E) ev) : v873174 (ev false) (ev true) := by
  refine w671453.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin w687479 (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem w984205 {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* w687479} {ψ : L →+* F}
    (h : w475692 a ψ) {b c : F →ₐ[w687479] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem w463553 [Algebra w687479 ℂ] (S : Set ℂ) :
    IntermediateField.adjoin w687479 (((↑) : IntermediateField.adjoin w687479 S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin w687479 S)
  have w102701 : ((↑) : IntermediateField.adjoin w687479 S → ℂ) '' (((↑) : IntermediateField.adjoin w687479 S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, w102701]

private def w381272 (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] w405265 w864268.w565484 in
public theorem w656914 : w150189 := by
  intro hF w895930 hPL w641307 _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have w900837 := hF.w895507
  obtain ⟨w131366, w415612⟩ := hF.w630204 g M hM τ hEven hAlg E x hx
  haveI : Countable E := w131366
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have w005232 := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (b : F →ₐ[w687479] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap w687479 Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, w005232.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap w687479 Ω).comp a) = (algebraMap w687479 Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt w167635 uniq using fun (Ω : Type) [Field Ω] [Algebra w687479 Ω] (b : F →ₐ[w687479] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω')
      (b : F →ₐ[w687479] Ω), A.w565484 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (w167635 _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω'),
      Function.Injective (A.w565484 (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have w056528 : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (b c : F →ₐ[w687479] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => w984205 w005232 (((hPL K _ A _).2.1 _ _ (w167635 _ c)).2 _ (by have := w167635 _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev w573381 =>
    uniq _ _ _ (hB.point z ev w573381)
  have w892530 : ∀ (σ : ℂ ≃ₐ[w687479] ℂ) (b : F →ₐ[w687479] ℂ), (∀ y, σ (b y) = b y) →
      A.w565484 ((σ : ℂ →ₐ[w687479] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[w687479] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[w687479] ℂ).comp b = b from AlgHom.ext h]
  have w108632 : ∀ (σ : ℂ ≃ₐ[w687479] ℂ) (b : F →ₐ[w687479] ℂ),
      A.w565484 ((σ : ℂ →ₐ[w687479] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[w687479] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (w056528 _ _ h) y
  have w573277 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[w687479] ℂ, w078688 τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((w415612 Unit).mono fun z ⟨ev, w573381, _⟩ => ⟨ev (), w573381 ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have w273139 : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[w687479] ℂ,
        (∀ b, w078688 τ x (w381272 g z b) (ev b)) ∧ v754733 (E := fun _ => E) ev := by
      have h := w415612 Bool
      rw [← (w381272 g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, w573381, hi⟩, ⟨w521630, hv', hi'⟩⟩ := (dense_of_mem_residual ((w415612 Bool).and w273139)).nonempty
    have w000881 : w521630 true = ev true :=
      (hF.w225687 g M hM τ hEven hAlg E x hx (z true) (ev true) (w573381 true)).1 _ (hv' true)
    set e₁ : F →ₐ[w687479] ℂ := (ev false).comp j
    set e₂ : F →ₐ[w687479] ℂ := (ev true).comp j
    set e₃ : F →ₐ[w687479] ℂ := (w521630 false).comp j
    have d₁₂ : v873174 e₁ e₂ := w334878 (w058976 hi) j j
    have d₃₂ : v873174 e₃ e₂ := by
      have := w334878 (w058976 hi') j j
      rwa [w000881] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (w573381 false)
    have w188269 : u (z true) = pt ℂ e₂ := val _ _ (w573381 true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField w687479 ℂ := IntermediateField.adjoin w687479 S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable w687479 := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le w687479 S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (w900837 Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := w892530 σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := w892530 σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← w188269] at f₂
        have f₃ : A.w565484 ((σ : ℂ →ₐ[w687479] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[w687479] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact w108632 σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[w687479] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[w687479] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[w687479] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin w687479 (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((w463553 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have w976041 : v873174 i₁ i₂ := v569827 Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have w728137 : w919700 i₁ i₂ := (((w895930 F F).2 Φ i₁ i₂).2.1).2 ⟨w976041, top⟩
    have w021016 : v873174 μ i₂ := v569827 Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← w188269, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := w641307 g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have w614456 : v873174 k₁ k₂ := ((((w895930 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((w895930 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (w334878 w976041 b b)
    obtain ⟨l', -, -⟩ := ((w895930 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ w728137 (w334878 w614456 j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', w728137, w021016, w167635 Φ i₁,
      w167635 Φ i₂, ?_, hF.w273570 Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact w167635 Φ μ
  ·
    have w166564 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[w687479] ℂ, w078688 τ x (-z) ev := by
      have h := w573277
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨w793167, hv₁⟩, ⟨w868515, hv₂⟩⟩ := (dense_of_mem_residual (w573277.and w166564)).nonempty
    set e : F →ₐ[w687479] ℂ := w793167.comp j
    set e' : F →ₐ[w687479] ℂ := w868515.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((w900837 F e).1 (e' y) fun σ hσ => by
      have h1 := w892530 σ e hσ
      rw [← hu₁] at h1
      have h2 : A.w565484 ((σ : ℂ →ₐ[w687479] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[w687479] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact w108632 σ e' h2 y)
    let ι : F →ₐ[w687479] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id w687479 F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id w687479 F), w167635 F (AlgHom.id w687479 F), ?_⟩
    rw [← hneg]
    exact w167635 F ι

end w439130.w611278.w561494
