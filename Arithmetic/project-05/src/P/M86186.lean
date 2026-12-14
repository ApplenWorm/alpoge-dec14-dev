module
public import P.M48503
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial TensorProduct

private theorem w825370 {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : w309589 E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [w883088.w075495] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem w954399 {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    w309589 E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let w571457 : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let w425399 : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have w288007 : ∀ a, w571457 (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have w540535 : ∀ a, w425399 (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let w396367 : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have w062960 : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a w396367) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have w554890 : Function.Injective w571457 := by
    refine (injective_iff_map_eq_zero w571457).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg w571457 (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, w288007] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := w825370 w571457 w554890 w425399
    (Sum.elim (fun l => IsLocalization.mk' B (w l) w396367) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [w062960 w571457 _ (by rwa [w288007]), w288007, w288007]
    | inr l => simp only [Sum.elim_inr]; rw [w288007]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [w062960 w425399 _ (by rwa [w540535]), w540535, w540535]
    | inr l => simp only [Sum.elim_inr]; rw [w540535]

private theorem w958407 {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem w713358 {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem w824842 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {K : Type} [Field K] [Algebra k K] {P : ω.v294081 K} {x y : Fin (r + 1) → K} (hx : P.v753664 x)
    (hy : P.v753664 y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.w317189 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem w730860 {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (w573381 : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have w498977 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have w295084 : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, w498977 j⟩
  let g' : p → F := fun j => ⟨g j, w295084 j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have w428092 : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq w428092)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (w573381 j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 w498977)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem w893762 {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section w552288

variable (S : w192698) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem w236925 {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.v294081 K} {p q : S.G.v294081 M}
    (z z' : Fin (S.r + 1) → A) (hP : P.v753664 fun l => i (z l)) (hp : p.v753664 fun l => φ (z l))
    (hQ : Q.v753664 fun l => i (z' l)) (hq : q.v753664 fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).v753664 (fun l => i (w l)) ∧ (p + q).v753664 fun l => φ (w l) := by
  obtain ⟨J, w513829, -⟩ := S.w255103 i hi φ
  exact (w513829 _ _).1 (J.add_mem ((w513829 P p).2 ⟨z, hP, hp⟩) ((w513829 Q q).2 ⟨z', hQ, hq⟩))

private theorem w203207 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.v294081 C}
    {w484959 : Fin (S.r + 1) → C} (hκ : κ.v753664 w484959) {w737203 : Fin (S.r + 1)} (w770581 : w484959 w737203 = 1) (δ : S.G.v294081 L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.v294081 M}
    {x y : Fin (S.r + 1) → M} (hX : X.v753664 x) (hxo : x w737203 = 1) (hη : η.v753664 y) (hyo : y w737203 = 1)
    (hκη : κ.w440010 S.E η) (w843660 : δ.w440010 S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).v753664 x₂ ∧ x₂ w737203 = 1 ∧
      w309589 S.E (Sum.elim x₂ fun l => i (w484959 l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, w614661, w204492, w319412, -, -, hs⟩ := w843660.w196662 S.homogeneous
  obtain ⟨w312526, w060867⟩ := w883088.w116598 (E := S.E) w484959 y
    ((w473788.v294081.w486827 hκ hη w770581 hyo).1 hκη)
  obtain ⟨w643293, w792448⟩ := w883088.w116598 (E := S.E) ξ w614661 hs
  let A := (aeval w484959 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have w911876 : Function.Injective iR := w958407 i i' hi w484959 ξ
  let w787475 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap w312526 w643293
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨w484959 l, MvPolynomial.X l, aeval_X w484959 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (w484959 l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have w694113 : ∀ l, w787475 (z l) = y l := fun l => by simp [w787475, z, w060867]
  have w033666 : ∀ l, w787475 (z' l) = w614661 l := fun l => by simp [w787475, z', w792448]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).v753664 fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.w508735 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).v753664 fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.w508735 S.homogeneous (i'.restrictScalars S.k) w204492
  have hp : η.v753664 fun l => w787475 (z l) := by simpa only [w694113] using hη
  have hq : (X - η).v753664 fun l => w787475 (z' l) := by simpa only [w033666] using w319412
  obtain ⟨w, hw1, w503105⟩ := w236925 S iR w911876 w787475 z z' hP hp hQ hq
  rw [add_sub_cancel] at w503105
  obtain ⟨u, -, hxu⟩ := w503105.w317189 hX
  have hxl : ∀ l, x l = u * w787475 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * w787475 (w w737203) = 1 := (hxl w737203).symm.trans hxo
  have w227239 : w787475 (w w737203) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w w737203) ≠ 0 := fun h => w227239 (by rw [w911876 (h.trans (map_zero iR).symm), map_zero])
  have hspec := w954399 iR w911876 w787475 (w w737203) w227239 w z
  have hx' : ∀ l, w787475 (w l) / w787475 (w w737203) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, w694113] at hspec
  refine ⟨fun l => iR (w l) / iR (w w737203), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem w325267 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.v294081 C}
    {w484959 : Fin (S.r + 1) → C} (hκ : κ.v753664 w484959) {δ : S.G.v294081 L} {b : Fin (S.r + 1) → L} (hb : δ.v753664 b)
    {w737203 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).v753664 x₂) (hxo : x₂ w737203 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (w484959 l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (w484959 l)) fun l => i' (b l)))
  let A := (aeval w484959 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have w911876 : Function.Injective iR := w958407 i i' hi w484959 b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨w484959 l, MvPolynomial.X l, aeval_X w484959 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).v753664 fun l => iR (z l) := by
    simpa [iR, z] using S.G.w508735 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).v753664 fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.w508735 S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := w236925 S iR w911876 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval w484959 p) * i' (aeval b p') ∈ V
      rw [← w883088.w075495, ← w883088.w075495]
      exact mul_mem (w713358 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (w713358 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.w317189 h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w w737203) = 1 := (hxl w737203).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end w552288

variable (S : w192698) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w688286 (δ : S.G.v294081 L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.v753664 b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (w555256 : S.G.v294081 Ω) (w737203 : Fin (S.r + 1)) (w972207 : Fin (S.r + 1) → Ω) (hx : w555256.v753664 w972207) (hxo : w972207 w737203 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => w972207 t)
    (κ : S.G.v294081 C) (w484959 : Fin (S.r + 1) → C) (hκ : κ.v753664 w484959) (w770581 : w484959 w737203 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (w484959 '' ↑(T₀ \ t))) (w484959 l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.w440010 S.E (w555256 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.v294081 M) (x : Fin (S.r + 1) → M) (hX : X.v753664 x) (w151711 : x w737203 = 1)
    (η : S.G.v294081 M) (y : Fin (S.r + 1) → M) (hκη : κ.w440010 S.E η) (w843660 : δ.w440010 S.E (X - η))
    (hη : η.v753664 y) (hyo : y w737203 = 1) :
    w309589 S.E (Sum.elim w972207 fun l => algebraMap C Ω (w484959 l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := w883088.w384627 S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have w604525 := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have w249735 : κ.w440010 S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    w473788.v294081.w068481 (AlgHom.id S.E C) (fun _ _ h => h) ι w484959 (by simpa using hκ)
      (by simpa [← hι] using w604525)
  obtain ⟨x₂, hx₂, w027124, hgen⟩ := w203207 S i i' hi hκ w770581 δ hx hxo w604525
    (by simp [w770581]) w249735 hδ
  obtain ⟨x₂', hx₂', w242991, w728969⟩ := w203207 S i i' hi hκ w770581 δ hX w151711 hη hyo hκη w843660
  obtain rfl := w824842 hx₂' hx₂ w242991 w027124
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (w484959 s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (w484959 l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (w893762 i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (w893762 i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have w573381 : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (w484959 l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (w325267 S i i' hi hκ hb hx₂' w242991 l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have w974735 := w730860 _ g w573381
  have w800715 : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim w972207 fun l => algebraMap C Ω (w484959 l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim w972207 fun l => algebraMap C Ω (w484959 l)))
    let f : T₀ → F := fun s => ⟨w972207 s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (w484959 l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim w972207 fun l => algebraMap C Ω (w484959 l)))) := by
    refine w974735.trans (le_trans ?_ w800715)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact w728969 q (w883088.w570264 _ _ hgen ht q hq)

end w387988.w430892.w651656
