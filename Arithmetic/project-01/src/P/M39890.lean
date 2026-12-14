import P.M41489
import P.M65629
import P.M40840
set_option autoImplicit false

namespace w858682.P.w891315
end w858682.P.w891315
namespace w438756.P.w891315
open w858682 w858682.P.w891315
variable [v139598]
open MvPolynomial w955610 E291425 w740347 w456828 w439130.V.w618655 Set
open Matrix hiding map map_injective
open Fintype (card)
open w456828.B.w472507 (w876644)
noncomputable section
attribute [local irreducible] w456828.w731930 w456828.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem v957874 [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (w387038 M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (w387038 M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ w001567 Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → w387038 M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (w645496.v003604 I _).1 (v509008 ((w645496.w319817 I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show w645496.v325187 φ _ = _ from map_sum (AddMonoidHom.mk' _ (w645496.w575083 φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, w645496.w707144, w645496.w924197]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (w000881 (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem w951490 [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : w874281 O (s ∘ e) = w874281 O s := by
  rw [w874281, w874281, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem w509293 [Algebra Ω L] {M e : ℕ} {P : w387038 M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = w001209 (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (w676138 h).imp fun α u x => by
  rw [← w927671]; exact congrArg (aeval x) u.symm
theorem v662648 [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : w544874 Ω v (g + e) (w001209 (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold w001209
  refine w977770 (s := Finset.univ) fun μ => w544874.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(w849119 (s := Finset.univ) fun l => w445775 (v := v) (.inr (s l)) (μ l)).up e.le, w489252]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem w296783 (h : w854558 g y a) : w272355 ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem v784864 (i : AlgebraicIndependent ℚ y) (h : w854558 g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := w296783 h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem w331580 (h : B.w889322 g y v) (l : g ≤ g') : w821864 ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (w296783 (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem w002935 (h : B.w889322 g y v) (l : g ≤ g') (e : ι ≃ τ) : B.w889322 g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (w876644 (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.w193593.w180293 l u.2.1, u.2.2⟩⟩
theorem w331700 (al : w655437) (h : w821864 ℚ g y v) (l : 1 ≤ g) (p : w544874 ℚ v g a) : w272355 ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : w655437) (h : B.w889322 (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, w544874 ℚ v (T n m) (s i)) : w821864 ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := w161764 (w938509 (k := n) (x := m) le_rfl)
  ⟨h.1, w161764 (w490915 (le_self_add.trans h.2.1) c), fun i => (w331700 al (w331580 h le_rfl) v356603 (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.w438756.P.gen (al : w655437) (w510753 : w672629) (ke : w220639) : w802107 := by
  classical
  rintro M κ δ k j G U D R hk w766485 m hm ⟨A, w, le, w858843, co, sl, w086941⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, w838305⟩, x0, tb, xa, sp⟩ := R.w715738 m
  have w874362 := (w433651 50 j).trans hm
  have m0 : 65536 ≤ m := (w896229 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have w153041 : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have w425014 : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have w445233 : v ∘ w899098 R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ w899098 R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.w002935.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (v784864 R.w002935.1 (R.w002935.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have w828903 : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.w889322 (T 3 m) (v ∘ w899098 R m) v := ⟨ty.1, w490915 (w794073 w162210 (w245350 w162210 w162210)) (w794073 w162210 (w245350 w162210 w162210)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.w193593.w180293 (w718892 3 w874362) u.2.1, u.2.2⟩) (show w854558 j _ (v l) from l.rec (fun l => w876644 (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.w002935.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => w876644 _ (Option.map_injective (w828903 p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have w014643 := (isTranscendenceBasis_equiv S).2 ty
  choose w385141 hD using fun a => w645496.w917704 w014643 fun b => if a = b then 1 else 0
  have cr : w963519 ℚ w385141 (v ∘ w899098 R m ∘ S) := ⟨w014643, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have w596062 : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine w240329 (k := ℚ) (β := R.β ∘ R.S) (v784864 ?_ (xa i l))
    convert ty.1.comp _ (w828903 i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, w196953 R.Ω fun i l => P a l i := fun a i => (w397363 tb.1 i).imp fun K h => ⟨fun i' u l => w468006 (fun l => h.1 i' u _ (w596062 i' l)) _,
    v957874 R.hom R.dim K (R.w281695 K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => w509293 (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = w001209 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (w001209 · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have w462872 : ∀ a l i, w544874 ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := w544874 ℚ v _)
    ((v662648 (c1 a l) (Prod.mk i)).up (w490915 (j := 0) v356603 (v356603 (by have := a.2; omega))))
  have w595371 : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, w544874 ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, w780697, w991243⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (w331580 R.w002935 (w718892 _ w874362)) (fun a => by rw [← w445233]; exact val al (w002935 F (w459084 (by omega) le_rfl) (.refl _)) (w161764 h) (p a)) e
    choose q w087246 w105579 using w991243
    obtain rfl := funext w105579
    exact ⟨q, fun l => w161764 ((w087246 l).trans (w938509 le_rfl)), u1, w780697⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := w828118 (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (w595371 (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (w235580 (w162210 ((w425014 1).trans le_self_add))) (fun _ => Option.rec (((w445775 (v := v) (.inr (i₀, u.1)) 1).mul (w462872 0 u.2 i₀)).up
        (w161764 (w490915 (j := 1) v356603 le_rfl))) fun l => (w489252.v121055 (w462872 1 l i₀)).up (w459084 (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, w544874 ℚ v (T 2 m) (t a J) := fun a J => (w849119 fun i => w462872 a _ i).up (by simpa using v274435 (j := 1) (a := m) v356603 le_rfl)
  have w790841 : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 w385141 (η * ∑ K, C₀ J K • t a K) (δ ^ m) (w874281 · (v512875 R (w a) m v)) := fun a => (w086941 a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n w385141 _ x cr ⟨x1, w838305⟩ fun i => (S i).rec (motive := fun s => v (w899098 R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => w790841 _ _⟩
  choose C₀ C1 η w305028 w449444 w550086 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := w245350 (w235580 w162210) (w621005 w162210 w162210)
  have w965897 : ∀ a, w a ≤ T 3 m := fun a => (w858843 a).trans (v274435 v356603 (w490915 (w490915 v356603 v356603) v356603))
  have fs : ∀ a, w821864 ℚ (T (4 * m + 7 + 9) m) ((v ∘ w899098 R m) ∘ S) (v512875 R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (w002935 F (w459084 (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (w161764 cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (v512875 R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (w191064 R (n := m) (by omega) (by omega) le_rfl le_rfl (w965897 a) _).1, (aeval_map_algebraMap ℚ _ _).trans (w042313 R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (v224196 (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (w510753 ℚ L n w385141 _ cr _ _ _ v _ (w331580 (w002935 F le_rfl S) (w459084 (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (w397966 R.top (mul_mem (w305028 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        w468006 (w790841 i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [w951490] using w550086 a J)⟩).imp fun _ h => ⟨fun o => w161764 ((h.1 o).trans (w490915 (w938509 le_rfl) (w938509 le_rfl))), h.2⟩
  obtain ⟨π, w553975, w837908, w358770⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have w908345 : card (Fin m → Fin (A.r a)) ≤ T 2 m := w621005 w162210 (w162210 ((w425014 a).trans le_self_add))
    w749805 (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).w401430 (C1 a) (mul_ne_zero w837908 (w449444 a)) (fun J => (w358770 a J).trans (mul_assoc _ _ _).symm) (w595371 _ .id (w245350 w908345 w908345)
      fun J l => (w405470 (fun K => ⟨_, w553975 (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (w490915 le_rfl (w459084 (by omega) le_rfl)))
  choose B w747348 w583709 w462446 using hC
  exact ⟨{
    L := L, v := v, n := n, w385141 := w385141, S := S, w074208 := cr, w002935 := w002935 F (w459084 (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, w858843 := w858843, c := c, P := P, hP := hP, i₀ := i₀, w996693 := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (w425014 a)
    w829616 := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).v121055 (Fin.castLE_injective (w425014 a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (w583709 a))
    ne := Option.rec w837908 fun s => (w358770 _ _).trans_ne (mul_ne_zero w837908 (mul_ne_zero (w449444 _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).w401430 _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using w462446 a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (w718892 _ hm), d1, w747348, fun o => w161764 (w553975 o)⟩
    reg := fun a J => by rw [w358770, mul_div_cancel_left₀ _ w837908]; exact w550086 a J }⟩

end
end w438756.P.w891315
