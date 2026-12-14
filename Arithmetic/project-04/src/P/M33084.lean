import Mathlib
set_option autoImplicit false

namespace w740347.w196953.N
open MvPolynomial IntermediateField Set Function
noncomputable section
variable {Ω σ α : Type} [Field Ω] {I : Ideal (MvPolynomial σ Ω)} {κ m : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω}
  {B B' : Type} [CommRing B] [Algebra Ω B] [CommRing B'] [Algebra Ω B'] {x : σ → B}
theorem w387345 {P : MvPolynomial σ Ω} {d : ℕ} (h : P.IsHomogeneous d) (t : B) (x : σ → B) : aeval (t • x) P = t ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have : ∑ i ∈ e.support, e i = d := by_contra fun n => mem_support_iff.1 he (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w468006 (f : B →ₐ[Ω] B') (x : σ → B) (P : MvPolynomial σ Ω) : aeval (f ∘ x) P = f (aeval x P) := (comp_aeval_apply x f P).symm
variable (I ℓ) in
structure w417231 : Prop where
  hom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I
  w281695 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  one : ∀ a, (ℓ a).IsHomogeneous 1
  rel : ∀ j, ∃ p : Polynomial (MvPolynomial (Fin (κ + 1)) Ω), p.Monic ∧ p.eval₂ (aeval ℓ).toRingHom (X j) ∈ I
variable (I ℓ)
def w430761 (x : σ → B) : Prop := ∀ P ∈ I, aeval x P = 0
def w396723 (x : σ → B) : Prop := w430761 I x ∧ aeval x (ℓ 0) = 1
def w580876 (x : σ → B) (k : Fin κ) : B := aeval x (ℓ k.succ)
def w997872 (E : Type) [CommRing E] [Algebra E B] (z : Fin m → σ → B) : Prop :=
  (∀ i, w396723 I ℓ (z i)) ∧ AlgebraicIndependent E fun p : Fin m × Fin κ => w580876 ℓ (z p.1) p.2
variable {I ℓ}
theorem w238921 {f : B →ₐ[Ω] B'} (i : Injective f) : w430761 I (f ∘ x) ↔ w430761 I x :=
  forall₂_congr fun P _ => by rw [w468006, map_eq_zero_iff f i]
theorem w429067 {f : B →ₐ[Ω] B'} (i : Injective f) : w396723 I ℓ (f ∘ x) ↔ w396723 I ℓ x :=
  and_congr (w238921 i) (by rw [w468006, map_eq_one_iff f i])
theorem w338570 (f : B →ₐ[Ω] B') : w580876 ℓ (f ∘ x) = f ∘ w580876 ℓ x := _root_.funext fun _ => w468006 f x _
theorem w997872.v122109 {E : Type} [CommRing E] [Algebra E B] {z : Fin m → σ → B} (h : w997872 I ℓ E z) (i : Fin m) : AlgebraicIndependent E (w580876 ℓ (z i)) :=
  h.2.comp (Prod.mk i) (Prod.mk_right_injective i)
section
variable {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
variable (E) in
theorem w333897 (w : α → L) : ∃ v : α → adjoin E (range w), (adjoin E (range w)).val ∘ v = w ∧ adjoin E (range v) = ⊤ :=
  ⟨fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl, IntermediateField.map_injective (adjoin E (range w)).val (by
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; rfl)⟩
theorem w735673 (S : Type) [CommRing S] [IsDomain S] [Algebra E S] [Algebra S L] [IsScalarTower E S L] {w : α → L}
    (t : adjoin E (range w) = ⊤) (h : ∀ i, IsAlgebraic S (w i)) : Algebra.IsAlgebraic S L := ⟨fun a => by
  have m := t.ge (mem_top (x := a))
  induction m using adjoin_induction with
  | mem a h' => obtain ⟨i, rfl⟩ := h'; exact h i
  | algebraMap c => rw [IsScalarTower.algebraMap_apply E S L]; exact isAlgebraic_algebraMap _
  | add _ _ _ _ u v => exact u.add v
  | inv _ _ u => exact u.inv
  | mul _ _ _ _ u v => exact u.mul v⟩
theorem w468310 {w : α → L} {w' : α → L'} (t : adjoin E (range w) = ⊤) (h : ∀ P : MvPolynomial α E, aeval w P = 0 ↔ aeval w' P = 0) :
    ∃ ψ : L →ₐ[E] L', ∀ i, ψ (w i) = w' i := by
  have : IsFractionRing (aeval (R := E) w).range L := IsFractionRing.of_field _ _ fun a =>
    let ⟨r, s, e⟩ := (mem_adjoin_range_iff E w a).1 (t.ge mem_top)
    ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, e⟩
  let g := (Ideal.Quotient.liftₐ _ (aeval w') fun P p => (h P).1 p).comp (Ideal.quotientKerEquivRange (aeval (R := E) w)).symm.toAlgHom
  have e : ∀ P, g ⟨_, P, rfl⟩ = aeval w' P := fun P => congrArg (Ideal.Quotient.liftₐ _ (aeval w') fun P p => (h P).1 p)
    ((Ideal.quotientKerEquivRange (aeval (R := E) w)).symm_apply_apply (Ideal.Quotient.mk _ P))
  have i : Injective g := (injective_iff_map_eq_zero g).2 (by
    rintro ⟨_, P, rfl⟩ z
    exact Subtype.ext ((h P).2 ((e P).symm.trans z)))
  refine ⟨IsFractionRing.liftAlgHom i, fun j => ?_⟩
  rw [← aeval_X (R := E) w j, ← aeval_X (R := E) w' j, ← e]
  exact IsFractionRing.lift_algebraMap (g := g.toRingHom) i ⟨_, X j, rfl⟩
end
variable (h : w417231 I ℓ)
include h
theorem w417231.smul (z : w430761 I x) (t : B) : w430761 I (t • x) := fun P p => by
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun d _ => by rw [w387345 (homogeneousComponent_isHomogeneous d P), z _ (h.hom P p d), mul_zero]
theorem w417231.v957874 (t : B) (a) : aeval (t • x) (ℓ a) = t * aeval x (ℓ a) := by rw [w387345 (h.one a), pow_one]
section
variable (S : Type) [CommRing S] [Algebra Ω S] [Algebra S B] [IsScalarTower Ω S B]
theorem w417231.int (z : w430761 I x) (u : ∀ a, aeval x (ℓ a) ∈ range (algebraMap S B)) (j : σ) : IsIntegral S (x j) := by
  choose s hs using u
  obtain ⟨p, a, b⟩ := h.rel j
  refine ⟨p.map (aeval s).toRingHom, a.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← z _ b, show (algebraMap S B).comp (aeval s).toRingHom = (aeval x).toRingHom.comp (aeval ℓ).toRingHom from
    ringHom_ext (fun c => by simp [← IsScalarTower.algebraMap_apply]) fun i => by simp [hs]]
  exact (congrArg (p.eval₂ _) (aeval_X x j).symm).trans (Polynomial.hom_eval₂ p _ (aeval x).toRingHom _).symm
theorem w417231.w318804 (z : w396723 I ℓ x) (u : ∀ k, w580876 ℓ x k ∈ range (algebraMap S B)) (j : σ) : IsIntegral S (x j) :=
  h.int S z.1 (Fin.cases ⟨1, (map_one _).trans z.2.symm⟩ u) j
end
variable {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L'] [Algebra Ω E] [Algebra Ω L] [Algebra Ω L']
  [IsScalarTower Ω E L] [IsScalarTower Ω E L']
theorem w417231.w658563 {z : σ → L} {w : σ → L'} (a : w396723 I ℓ z) (i : AlgebraicIndependent E (w580876 ℓ z)) (b : w396723 I ℓ w) {P : MvPolynomial σ E}
    (e : aeval z P = 0) : aeval w P = 0 := by
  have := h.w281695 E
  let A := MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap Ω E))
  let t : A := Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap Ω E) (ℓ 0))
  let ξ : σ → Localization.Away t := fun j => algebraMap A _ (Ideal.Quotient.mk _ (X j))
  have e1 : ∀ Q : MvPolynomial σ E, aeval ξ Q = algebraMap A _ (Ideal.Quotient.mk _ Q) := fun Q => DFunLike.congr_fun (algHom_ext
    (f := aeval ξ) (g := (IsScalarTower.toAlgHom E A _).comp (Ideal.Quotient.mkₐ E _)) fun j => aeval_X _ j) Q
  have e2 := IsLocalization.Away.mul_invSelf (S := Localization.Away t) t
  generalize IsLocalization.Away.invSelf (S := Localization.Away t) t = u at e2
  have F : ∀ (L : Type) [Field L] [Algebra E L] [Algebra Ω L] [IsScalarTower Ω E L] (w : σ → L), w396723 I ℓ w →
      t ≠ 0 ∧ ∃ f : Localization.Away t →ₐ[E] L, f ∘ (u • ξ) = w := fun L _ _ _ _ w b => by
    let f : A →ₐ[E] L := Ideal.Quotient.liftₐ _ (aeval w) ((Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := E) w))).2
      fun Q q => (aeval_map_algebraMap E w Q).trans (b.1 Q q))
    have f1 : f t = 1 := (aeval_map_algebraMap E w _).trans b.2
    let g : Localization.Away t →ₐ[E] L := IsLocalization.liftAlgHom (M := Submonoid.powers t) (f := f) (by
      rintro ⟨_, n, rfl⟩
      simp [f1])
    have g1 : ∀ c, g (algebraMap A _ c) = f c := IsLocalization.lift_eq _
    have g2 := congrArg g e2
    rw [map_mul, g1, f1, one_mul, map_one] at g2
    exact ⟨fun z => by simp [z] at f1, g, _root_.funext fun j => (map_mul g _ _).trans (by rw [g2, one_mul, g1]; exact aeval_X w j)⟩
  have n : w396723 I ℓ (u • ξ) := ⟨h.smul (fun Q q => by
    rw [← aeval_map_algebraMap E, e1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ q), map_zero]) u, by
    rw [h.v957874, ← aeval_map_algebraMap E, e1, mul_comm, e2]⟩
  obtain ⟨t0, f, rfl⟩ := F L z a
  obtain ⟨-, g, rfl⟩ := F L' w b
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors t0)
  generalize u • ξ = ζ at n e i
  rw [w468006] at e ⊢
  rw [show aeval ζ P = 0 from by_contra fun c => Ideal.under_ne_bot_of_integral_mem (R := (aeval (R := E) (w580876 ℓ ζ)).range)
    (I := RingHom.ker f) c e ?_ (eq_bot_iff.2 ?_), map_zero]
  · clear e c
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C, IsScalarTower.algebraMap_apply E (aeval (R := E) (w580876 ℓ ζ)).range]; exact isIntegral_algebraMap
    | add _ _ u v => rw [map_add]; exact u.add v
    | mul_X _ j u => rw [map_mul, aeval_X]; exact u.mul (h.w318804 _ n (fun k => ⟨⟨_, X k, rfl⟩, aeval_X _ k⟩) j)
  · rintro ⟨_, Q, rfl⟩ q
    rw [show w580876 ℓ (f ∘ ζ) = _ from w338570 (f.restrictScalars Ω)] at i
    obtain rfl := algebraicIndependent_iff.1 i Q ((w468006 f _ Q).trans q)
    exact Subtype.ext (map_zero _)
theorem w417231.v791119 [Algebra L L'] [IsScalarTower E L L'] {v : σ → L} (n : w396723 I ℓ v) (t : adjoin E (range v) = ⊤) {w : Fin (m + 1) → σ → L'}
    (g : w997872 I ℓ E w) (e : ∀ j, algebraMap L L' (v j) = w 0 j) : w997872 I ℓ L (Fin.tail w) ∧ ∀ P : MvPolynomial (Fin (m + 1) × σ) E,
      aeval (uncurry (Fin.tail w)) (aeval (fun p => Fin.cases (C (v p.2)) (fun i => X (i, p.2)) p.1 : _ → MvPolynomial (Fin m × σ) L) P) =
        aeval (uncurry w) P := by
  refine ⟨⟨fun i => g.1 _, ?_⟩, fun P => (w468006 ((aeval (R := L) (uncurry (Fin.tail w))).restrictScalars E) _ P).symm.trans (congrArg
    (fun u : Fin (m + 1) × σ → L' => aeval u P) (by
      funext ⟨i, j⟩
      cases i using Fin.cases <;> simp [uncurry, e, Fin.tail]))⟩
  let f := IsScalarTower.toAlgHom E L L'
  have w253539 : w580876 ℓ (w 0) = f ∘ w580876 ℓ v := (congrArg _ (_root_.funext e)).symm.trans (w338570 (f.restrictScalars Ω))
  have := w735673 (Algebra.adjoin E (range (w580876 ℓ v))) t fun j =>
    (h.w318804 _ n (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic
  have i := (AlgebraicIndependent.sumElim_iff (x := w580876 ℓ (w 0)) (y := fun p : Fin m × Fin κ => w580876 ℓ (Fin.tail w p.1) p.2)).1 (by
    convert g.2.comp (Sum.elim (Prod.map Fin.succ id) (Prod.mk 0)) (((Fin.succ_injective m).prodMap injective_id).sumElim
      (Prod.mk_right_injective 0) fun a b c => Fin.succ_ne_zero _ (congrArg Prod.fst c)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  refine (AlgebraicIndependent.of_ringHom_of_comp_eq ((f.comp (Algebra.adjoin E (range (w580876 ℓ v))).val).codRestrict
    (Algebra.adjoin E (range (w580876 ℓ (w 0)))) fun a => ?_).toRingHom (RingHom.id L') i.2
    (fun a b c => Subtype.ext (f.injective (congrArg Subtype.val c))) rfl).extendScalars L
  rw [w253539, range_comp, Algebra.adjoin_image]
  exact ⟨a, a.2, rfl⟩
theorem w417231.w805378 {z : Fin m → σ → L} {w : Fin m → σ → L'} (a : w997872 I ℓ E z) (b : w997872 I ℓ E w) (P : MvPolynomial (Fin m × σ) E) :
    aeval (uncurry z) P = 0 ↔ aeval (uncurry w) P = 0 := by
  induction m generalizing E with
  | zero => rw [eq_C_of_isEmpty P, aeval_C, aeval_C, map_eq_zero (algebraMap E L), map_eq_zero (algebraMap E L')]
  | succ m ih =>
    obtain ⟨v, w573381, t⟩ := w333897 E (z 0)
    generalize adjoin E (range (z 0)) = K at v w573381 t
    have n : w396723 I ℓ v := (w429067 (K.val.restrictScalars Ω).injective).1 (by rw [AlgHom.coe_restrictScalars', w573381]; exact a.1 0)
    obtain ⟨ψ, e⟩ := w468310 t (w' := w 0) fun Q => by
      rw [← map_eq_zero K.val, ← w468006, w573381]
      exact ⟨h.w658563 (a.1 0) (a.v122109 0) (b.1 0), h.w658563 (b.1 0) (b.v122109 0) (a.1 0)⟩
    let := ψ.toRingHom.toAlgebra
    have : IsScalarTower E K L' := .of_algebraMap_eq fun c => (ψ.commutes c).symm
    have : IsScalarTower Ω K L' := .of_algebraMap_eq fun c => ((ψ.restrictScalars Ω).commutes c).symm
    have : IsScalarTower Ω K L := .of_algebraMap_eq fun c => ((K.val.restrictScalars Ω).commutes c).symm
    obtain ⟨a1, a2⟩ := h.v791119 n t a (congrFun w573381)
    obtain ⟨w747348, w583709⟩ := h.v791119 n t b e
    rw [← a2, ← w583709]
    exact ih a1 w747348 _
omit [Algebra E L'] [IsScalarTower Ω E L'] in
theorem w417231.v584265 [Algebra.IsAlgebraic Ω E] {z : Fin m → σ → L} (a : w997872 I ℓ Ω z) (t : adjoin Ω (range (uncurry z)) = ⊤) (j : L →ₐ[Ω] L')
    (s : E →ₐ[Ω] L') (c : E) : s c = j (algebraMap E L c) := by
  let := s.toRingHom.toAlgebra
  have : IsScalarTower Ω E L' := .of_algebraMap_eq fun c => (s.commutes c).symm
  obtain ⟨ψ, e⟩ := w468310 (E := E) (adjoin_eq_top_of_adjoin_eq_top Ω t) (h.w805378 (w := fun i => j ∘ z i) ⟨a.1, a.2.extendScalars E⟩
    ⟨fun i => (w429067 j.injective).2 (a.1 i), by simp only [w338570]; exact (a.2.map' j.injective).extendScalars E⟩)
  obtain ⟨p, q, r⟩ := (mem_adjoin_range_iff Ω _ (algebraMap E L c)).1 (t.ge mem_top)
  have k := fun p => (w468006 (ψ.restrictScalars Ω) (uncurry z) p).symm.trans ((congrArg (aeval · p) (_root_.funext e)).trans (w468006 j (uncurry z) p))
  rw [show s c = ψ.restrictScalars Ω (algebraMap E L c) from (ψ.commutes c).symm, r, map_div₀, map_div₀, k, k]
theorem w417231.v675756 [CharZero Ω] {z : Fin m → σ → L} (a : w997872 I ℓ Ω z) (t : adjoin Ω (range (uncurry z)) = ⊤) {c : L} (i : IsAlgebraic Ω c) :
    c ∈ (⊥ : IntermediateField Ω L) := by
  have := adjoin.finiteDimensional i.isIntegral
  have u := h.v584265 (E := Ω⟮c⟯) a t (IsScalarTower.toAlgHom Ω L (AlgebraicClosure L))
  exact finrank_adjoin_simple_eq_one_iff.1 (le_antisymm ((AlgHom.card Ω Ω⟮c⟯ (AlgebraicClosure L)).ge.trans
    (Fintype.card_le_one_iff.2 fun s s' => AlgHom.ext fun d => (u s d).trans (u s' d).symm)) Module.finrank_pos)
omit h in
theorem v037707 {S : Type} [CommRing S] [IsDomain S] [Algebra S L] {x : σ → L} {t : L} (t0 : t ≠ 0) (u : ∃ j, x j = 1)
    (a : ∀ j, IsIntegral S ((t • x) j)) (j : σ) : IsAlgebraic S (x j) := by
  obtain ⟨i, u⟩ := u
  convert (a j).isAlgebraic.mul (a i).isAlgebraic.inv
  simp [u, mul_comm t, t0]
theorem w417231.nz (p : 0 < κ) {x : σ → L} (z : w430761 I x) (u : ∃ j, x j = 1) (d : Algebra.trdeg Ω (adjoin Ω (range x)) = κ) :
    aeval x (ℓ 0) ≠ 0 := fun e => by
  obtain ⟨v, w573381, t⟩ := w333897 Ω x
  generalize adjoin Ω (range x) = K at v w573381 t d
  subst w573381
  rw [w238921 K.val.injective] at z
  rw [w468006, map_eq_zero] at e
  obtain ⟨s, s0, q⟩ : ∃ s ≠ 0, s * w580876 ℓ v ⟨0, p⟩ = 0 ∨ s * w580876 ℓ v ⟨0, p⟩ = 1 := (eq_or_ne (w580876 ℓ v ⟨0, p⟩) 0).elim
    (fun q => ⟨1, one_ne_zero, .inl (by rw [q, mul_zero])⟩) fun q => ⟨_, inv_ne_zero q, .inr (inv_mul_cancel₀ q)⟩
  have := w735673 (Algebra.adjoin Ω (range fun k : {k // k ≠ (⟨0, p⟩ : Fin κ)} => w580876 ℓ (s • v) k)) t
    (v037707 s0 (u.imp fun j c => Subtype.ext c) (h.int _ (h.smul z s) (Fin.cases
      ⟨0, by rw [h.v957874, e, mul_zero, map_zero]⟩ fun k => (eq_or_ne k ⟨0, p⟩).elim (fun c => by
        rw [c, h.v957874]; exact q.elim (fun q => ⟨0, q.symm⟩) fun q => ⟨1, q.symm⟩) fun c => ⟨⟨_, Algebra.subset_adjoin ⟨⟨k, c⟩, rfl⟩⟩, rfl⟩)))
  have := (d.ge.trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω (range fun k : {k // k ≠ (⟨0, p⟩ : Fin κ)} => w580876 ℓ (s • v) k))).trans
    Cardinal.mk_range_le
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at this
  omega
theorem w417231.v784864 {z : Fin m → σ → L} (n : ∀ i, w396723 I ℓ (z i)) (t : adjoin Ω (range (uncurry z)) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin Ω (range fun p : Fin m × Fin κ => w580876 ℓ (z p.1) p.2)) L := w735673 _ t fun p =>
  (h.w318804 _ (n p.1) (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨(p.1, k), rfl⟩⟩, rfl⟩) p.2).isAlgebraic
theorem w417231.v777704 (p : 0 < κ) {x : Fin m → σ → L} (z : ∀ i, (w430761 I (x i) ∧ ∃ j, x i j = 1) ∧ Algebra.trdeg Ω (adjoin Ω (range (x i))) = κ)
    (d : Algebra.trdeg Ω (adjoin Ω (range (uncurry x))) = (m * κ : ℕ)) : ∃ (c : Fin m → adjoin Ω (range (uncurry x))) (w : Fin m → σ → _),
      (∀ i, c i ≠ 0 ∧ x i = (adjoin Ω (range (uncurry x))).val ∘ (c i • w i)) ∧ w997872 I ℓ Ω w ∧ adjoin Ω (range (uncurry w)) = ⊤ := by
  obtain ⟨v, w573381, t⟩ := w333897 Ω (uncurry x)
  generalize adjoin Ω (range (uncurry x)) = K at v w573381 t d
  obtain ⟨v, rfl⟩ : ∃ v', v = uncurry v' := ⟨curry v, rfl⟩
  obtain rfl : x = fun i => K.val ∘ v i := congrArg curry w573381.symm
  have c0 : ∀ i, aeval (v i) (ℓ 0) ≠ 0 := fun i e => h.nz p (z i).1.1 (z i).1.2 (z i).2 (by rw [w468006, e, map_zero])
  have n : ∀ i, w396723 I ℓ ((aeval (v i) (ℓ 0))⁻¹ • v i) := fun i =>
    ⟨h.smul ((w238921 K.val.injective).1 (z i).1.1) _, by rw [h.v957874, inv_mul_cancel₀ (c0 i)]⟩
  have t : adjoin Ω (range (uncurry fun i => (aeval (v i) (ℓ 0))⁻¹ • v i)) = ⊤ := eq_top_iff.2 (t.ge.trans
    (adjoin_le_iff.2 (range_subset_iff.2 fun q => by
      obtain ⟨j, e⟩ := (z q.1).1.2
      have e : v q.1 j = 1 := Subtype.ext e
      have s := subset_adjoin Ω (range (uncurry fun i => (aeval (v i) (ℓ 0))⁻¹ • v i))
      have := div_mem (s ⟨q, rfl⟩) (s ⟨(q.1, j), rfl⟩)
      simp only [uncurry, Pi.smul_apply, smul_eq_mul, e, mul_div_mul_left _ _ (inv_ne_zero (c0 _)), div_one] at this
      exact this)))
  have := h.v784864 n t
  exact ⟨_, _, fun i => ⟨c0 i, by rw [smul_inv_smul₀ (c0 i)]⟩,
    ⟨n, (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω _ (by simp [d])).1⟩, t⟩
end
end w740347.w196953.N
