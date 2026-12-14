import Mathlib
import P.M04783
import P.M27335
import P.M64909

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810099.w247991

open Filter Topology w099071 w733392
open w211692.Z (hyp)
open w598703 (w627172 v512875 w726142 v201174 v568159)

noncomputable section

theorem w447801 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((w627172 C x : ℕ) : ℕ∞) = w211692.v857391 C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem w739447 {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : w627172 C c ≤ w627172 C P := by
  have h1 := w211692.S.w156001.w736230 C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((w627172 C c : ℕ) : ℕ∞) ≤ (w627172 C P : ℕ) := by
    rw [w447801, w447801, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem w119619 {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem w471619 {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem w516425 {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : w211692.Z.v895175 F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem w425441 {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : w211692.Z.v895175 F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := w516425 f fun _ => 0

theorem w157444 {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (w211692.Z.v895175 F)]
    [Subsingleton (R →+* w211692.Z.v895175 F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (v512875 v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (v512875 v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem w214238 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    w627172 ℚ (v512875 w) ≤ w627172 ℚ (v512875 v) :=
  w598703.w645496.w471897.1 ℚ _ _ ι _ _ fun G hG => by
    rw [w157444, w425441] at hG ⊢
    exact h G hG

theorem w588839 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    w627172 ℚ (v512875 w) = w627172 ℚ (v512875 v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (w214238 v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (w214238 w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem w609815 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : w627172 C p = 0 := by
  simp [w627172, w211692.v857391, Set.range_eq_empty]

theorem w147765 {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : w627172 C P + w627172 ℚ c ≤ w627172 ℚ P := by
  classical
  have h3 : w598703.w857491 (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold w598703.w857491 w598703.w544947
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := w598703.w645496.w471897.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have w911673 : w627172 ℚ (Sum.elim P c) ≤ w627172 ℚ P := w739447 _ _ (Sum.rec (fun i => w119619 (w471619 P i)) h1)
  have h7 : w627172 C P ≤ w627172 C (Sum.elim Empty.elim (Sum.elim P c)) := w739447 _ _
    fun i => w119619 (w471619 (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, w609815] at h4
  omega

variable {E : w574323} {s : ℕ} {κ : Fin s → ℂ}

theorem w616877 (ac : w550012 E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → w492462 E)
    {P : ι → w355979 E} (hP : ∀ i, w102134 F (P i)) : w102134 F (v580090 a P) :=
  Finset.sum_induction _ (w102134 F) (fun u v hu w573381 => ((ac.2.2.1 F hF u v 0).2.1 hu).2 w573381)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem w707495 (σ : w400965 κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem w407310 (ac : w550012 E κ) (σ : w400965 κ) {ι : Type} (P : ι → w355979 E) (i : ι ⊕ ι) :
    co (w929870 σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (w707495 σ) (P i) 0 0).2.1, (ac.1 _ (w707495 σ) (P i) 0 0).2.2.1]

theorem w201841 {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → w355979 E) (i : ι) :
    v580090 (Pi.single i 1) P = P i := by
  unfold v580090
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem w228723 {ι : Type} [Fintype ι] (a : ι → w492462 E) (z : ι → ℂ) :
    v580090 a (fun i => (Submodule.Quotient.mk (z i) : w355979 E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (w171064 E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem w325898 {n : ℕ} {A B : Submodule (w492462 E) (Fin n → w492462 E)} (w583709 : w643057 E) (h : A ≤ B) : w407006 A ≤ w407006 B :=
  (w583709.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem w099102 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → v773960 E κ → w552546 E → w790561 E κ := by
  rintro E s κ bs w066881 wz n P0 w055743 ⟨σ, η, hG, hO⟩
  have hb := (w066881.1 n P0 w055743).1 σ
  have t1 : w549820 η ≤ w549820 fun m => w929870 (σ m) (P0 m) := (w214238 _ _ hG).trans (w588839 (fun m => co (P0 m))
    (fun m => co (w929870 (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => w407310 bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => w929870 (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, w354033 (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.w583709.1 (Fin n) (w102096 η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : w549820 (fun m => w802362 b (η m)) = w549820 fun m => w802362 b (P m) :=
    w588839 _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have w823203 : w726142 w340002 (fun m => co (η m)) + w549820 (fun m => w802362 b (η m)) ≤ w549820 η := by
    let _ := w598703.w411358 w340002 ℂ
    refine w147765 (C := w211692.Z.v895175 w340002) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (v512875 fun m => co (η m))))
        (w211692.Z.v895175 ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, w102134 F (hat fun m => v580090 (b l) (η m)) := fun l => by
        have w911673 := w616877 bs.act F (fun i => ⟨w211692.Z.w260469 (κ i), mem_algebraicClosure_iff.2
          (((bs.w927159.1 i).algHom w211692.Z.w260469.toRatAlgHom).tower_top _), h3 _ (bs.w927159.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (w119619 (w471619 _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (w119619 (w471619 _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [v580090, ← map_smul, ← map_sum] at w911673
        rwa [show (fun m => v580090 (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : w340002, algebraMap w340002 ℂ u = co (w802362 b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (w516425 _ _).mpr hu⟩
  have w874698 : w407006 (w102096 η) < n := (h2.and hO).exists.elim fun m hm => (w325898 bs.w583709 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, w694113⟩, w033666⟩, w574061⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b w874698 hi)).exists
  have w673434 := (w325898 bs.w583709 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (w156585 (P m)))).trans w694113.2.1
  omega

end

end w810099.w247991
