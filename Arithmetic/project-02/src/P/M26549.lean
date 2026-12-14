import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open CategoryTheory AlgebraicGeometry w919280

def w751722 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def w693821 {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem w700835 (G : w037467) (rank : v589840) (tangent : v732650)
    (w592527 : w246068) (w225687 : w189488) (restrict : v476997)
    (w212599 : w390374)
    (w151587 : w518864) (w289669 : w013625) (Φ : w919280) (E : Type) [Field E]
    [CharZero E] (φ : Φ.w233111 E) (z : φ.C.X) : Φ.v412393 (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.w196662 (φ.i z)
  rw [(w151587 Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : v586620 φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have w453528 : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, w453528⟩
  have hq : v586620 φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨w744595, w590809⟩ := w289669 Φ E φ χ.tow558414
  obtain ⟨t, ρ, hR⟩ := w744595 hq
  obtain ⟨hG, w718637, w114966, hlift⟩ := w590809 t ρ hR
  set w669257 := Algebra.adjoin E (Set.range ρ) with w221876
  let k : Type := φ.C.X.residueField z
  have w000881 : ∃ w733208 : w461946 z →+* k, ∀ f, w733208 f ≠ 0 ↔ w784698 z f.1 := by
    have w974735 : v586620 (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (w225687 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : w461946 z ≤ w461946 (v586620 (φ.C.X.fromSpecResidueField z)) := by rw [w974735]
    have hu : ∀ g, w784698 (v586620 (φ.C.X.fromSpecResidueField z)) g ↔ w784698 z g := by
      rw [w974735]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨w733208, w215382⟩ := w000881
  have hle : ∀ r ∈ w669257, r ∈ w461946 z := by
    intro r hr
    have hr' : r ∈ v124024 (φ.i ⁻¹ᵁ χ.U) := by rw [← w114966]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((w592527 φ.C.X).2.2 _ h a z w453528).1
  let ev : w669257 →+* k :=
    { toFun := fun r => w733208 ⟨r.1, hle r.1 r.2⟩
      map_one' := w733208.map_one
      map_mul' := fun x y => w733208.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := w733208.map_zero
      map_add' := fun x y => w733208.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.tow558414.B →+* w669257 := ρ.codRestrict w669257 (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra w669257 k := ev.toAlgebra
  let w680519 : Algebra E k := (ev.comp (algebraMap E w669257)).toAlgebra
  let w571457 : Algebra χ.tow558414.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.tow558414.A k :=
    ((ev.comp ρ').comp (algebraMap χ.tow558414.A χ.tow558414.B)).toAlgebra
  have : IsScalarTower E w669257 k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.tow558414.A χ.tow558414.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w307406 : ∀ b, algebraMap χ.tow558414.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (w592527 Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', w573381, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (w225687 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 w573381
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra w713276
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (w215382 _).1 w713276
  have hfst : ∀ x, ρ (algebraMap χ.tow558414.A χ.tow558414.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.tow558414.A χ.tow558414.B k, ∃ D : Derivation E w669257 k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (w751722 d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, w751722, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg w733208 (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, w751722, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap w669257 k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [w751722]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E w669257 r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap w669257 k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap w669257 k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨w693821 μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [w751722]
  obtain ⟨d, d', u, f, w713276⟩ := rank _ _ χ.δ χ.w829620 k w307406
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have w387345 := (G.w957077 E φ.C.field (G.w878208 E φ.C).1 w669257
    (w212599 E φ.C _ w669257 w718637 w114966)).2
  have := tangent E w669257 k w387345 D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact w713276 this

theorem w265256 : w449693 := by
  intro G rank tangent w592527 w225687 restrict w212599 w151587 w289669 Φ E _ _ φ
  have key := w700835 G rank tangent w592527 w225687 restrict w212599
    w151587 w289669 Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end w439130.w285463.v861911
