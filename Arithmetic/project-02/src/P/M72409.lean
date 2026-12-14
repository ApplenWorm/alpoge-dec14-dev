module
public import P.M48503
public import P.M60378
public import P.M84620
public import P.M92764
public import P.M03844

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656
open MvPolynomial w439130.V.w618655 w473788

variable (S : w192698) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w104839 {P : S.G.v294081 K₀} (hP : S.w213036 P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.v294081 M) : P.w440010 S.E X := by
  rw [← w192698.w223748, hP]
  intro q e hq w307406
  exact (w192698.w223748 S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => w307406 p (Set.mem_univ p)

private theorem w854602 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, w513829⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J w513829 => h J w513829)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem w275301 (δ : S.G.v294081 L) : ∃ e : S.G.v294081 S.E, δ.w440010 S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := v294081.w940428 S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := w854602 (E := S.E) (A := A) (one_ne_zero (α := A))
  let w427540 : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (w427540 l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval w427540 (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (w883088.w075495 (A.val.restrictScalars S.k) w427540 (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (w883088.w075495 (ψ.restrictScalars S.k) w427540 (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : w427540 o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.v294081 S.E, e.v753664 fun l => ψ (w427540 l) :=
    v294081.w345183 S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, v294081.w068481 A.val Subtype.val_injective ψ w427540 hb he⟩

theorem w295069 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (w573381 : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (w573381 i)

theorem w885311 {g : ℕ} (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.w402805 w737203 ζ) (w512847 : Z.v753664 ζ)
    (w222497 : AlgebraicIndependent S.E fun t : T₀ => ζ t) (w796781 : ∀ l, w854558 g (fun t : T₀ => ζ t) (ζ l))
    (w336062 : S.w213036 Z = Set.univ) (δ : S.G.v294081 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.w402805 o b) (hb : δ.v753664 b)
    (w521748 : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (w972207 : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).v753664 w972207 ∧
      w972207 w737203 = 1 ∧ w309589 S.E ζ w972207 ∧ w309589 S.E w972207 ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => w972207 s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := w883088.w384627 S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have w447369 : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with w472162
  obtain ⟨e, he⟩ := w275301 S δ
  have w497130 : ∀ p : S.G.v294081 S.E, (Z' + δ').w440010 S.E p := fun p => by
    have h1 : Z.w440010 S.E (p - e) := by
      have : p - e ∈ S.w213036 Z := by rw [w336062]; trivial
      exact this
    have h2 : (-δ).w440010 S.E (-e) := by simpa using w192698.w743429 S he (-1)
    have h3 := w473788.w606158.w897823 S.G S.homogeneous i₀ i₁ w447369 h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.w213036 (Z' + δ') = Set.univ := Set.eq_univ_of_forall w497130
  have w859824 : (Z' + δ').w440010 S.E Z := w104839 S hxu K₀ Z
  have w931850 : Z.w440010 S.E (Z' + δ') := w104839 S w336062 _ _
  have hx0 : (Z' + δ').1.rep w737203 ≠ 0 :=
    w859824.v915263 (v294081.w627354 _) w512847 (by rw [hZc.2.1]; exact one_ne_zero)
  set w972207 := ((Z' + δ').1.rep w737203)⁻¹ • (Z' + δ').1.rep with w569595
  have hxh : (Z' + δ').v753664 w972207 := (v294081.w627354 _).smul (inv_ne_zero hx0)
  have hxo : w972207 w737203 = 1 := by simp [w972207, hx0]
  have w141934 : w309589 S.E ζ w972207 := (v294081.w486827 w512847 hxh hZc.2.1 hxo).1 w931850
  have w858085 : w309589 S.E w972207 ζ := (v294081.w486827 hxh w512847 hxo hZc.2.1).1 w859824
  have hyi := w578328.w027764 i₀ i₁ w447369 w222497 w521748
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => w972207 s := by
    rw [algebraicIndependent_iff] at w222497 ⊢
    intro q hq
    apply w222497 q
    have h := w858085 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, w854558 g (fun s : T₀ => w972207 s) (w972207 l) := fun l => by
    obtain ⟨H, w152520, w954584, w387121⟩ := w796781 l
    refine ⟨H, w152520, w954584, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := w141934 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact w387121)
    rw [aeval_map_algebraMap, aeval_rename, ← e w972207] at h1
    exact h1
  have w868295 : ∀ l, w854558 g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, w152520, w954584, w387121⟩ := w796781 l
    refine ⟨H, w152520, w954584, ?_⟩
    have h := w883088.w075495 (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [w387121, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have w550172 : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => w972207 s) ∪ ζ' '' ↑T₀
  have w597214 : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (w972207 l) := fun l =>
    w625999 B _ (by rintro a ⟨s, rfl⟩; exact w597214 _ (Or.inl ⟨s, rfl⟩))
      (w592472 hxi (hxs l))
  have w518035 : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    w625999 B _ (by rintro a ⟨s, rfl⟩; exact w597214 _ (Or.inr ⟨s, s.2, rfl⟩))
      (w592472 w550172 (w868295 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range w972207 ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have w666530 : Z'.v753664 ζ' := S.G.w508735 S.homogeneous _ w512847
    have w868624 : δ'.v753664 b₁ := S.G.w508735 S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh w666530
    have hw : (Z' + δ' - Z').v753664 fun m => aeval (Sum.elim w972207 ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh w666530 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have w631577 : ∀ m, aeval (Sum.elim w972207 ζ') (S.G.law j m) ∈ F := fun m =>
      w295069 S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.w317189 w868624
    have hu' : u = (aeval (Sum.elim w972207 ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim w972207 ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (w631577 o)) (w631577 l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    w625999 B (Set.range w972207 ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, w518035 m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, w979298, w731994, hva, hcard⟩ := w149056 (fun s : T₀ => w972207 s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [w597214 _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, w972207,
    t, hxh, hxo, w141934, w858085, w979298, ?_, w731994, fun l => ⟨hva _ (w518035 l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end w387988.w430892.w651656
