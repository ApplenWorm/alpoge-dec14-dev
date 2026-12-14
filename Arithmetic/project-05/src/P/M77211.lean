module
public import P.M48503
public import P.M57073
public import P.M60378
public import P.M88644
public import P.M69894
public import P.M42211
public import P.M52624
public import P.M08889
public import P.M45019
public import P.M19450
public import P.M84247
public import P.M68954
public import P.M97706
public import P.M86462

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

namespace w842550

private theorem w730385 {S : w192698} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.w534570 g θ) :
    S.w534570 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, w611074, w741145⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, w611074.mono h, w741145⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem w326829 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : w913216 e w t) : w913216 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem w008698 {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : w440010 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let w876644 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ w876644 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp w876644 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ w876644 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ w876644 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp w876644)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem w462110 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem w711891 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') (hT : v483322 G)
    (w932139 : w301977 G G') (w707638 : w403482 G) (w378007 : w398376 G) (w190408 : w314576 G)
    (w602375 : w635549 G) (w226031 : w275913 G) (w569163 : w952844 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.v079265 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : v178736 σ)
    (w619246 : ∀ i, v686540 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.v294081 S.E)
    (hP : P.v753664 fun l => algebraMap F S.E (z l)) (w365465 : P.w662836 σ) :
    ∃ (H : AddSubgroup (S.G.v294081 S.E)) (Q : S.G.v294081 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.w635951 (G'' g) H ∧ Q.v753664 (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).w662836 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.w166049 z + w300917 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : w767388 G := w513829.1
  obtain ⟨hlt, -, -, w453135, hsum, -⟩ := w174552 G hG
  obtain ⟨o, hΛ, ho⟩ := hP.v283658
  have w884877 : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with w099048
  have hPx : P.v753664 x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.w402805 o x := ⟨hΛ, by simp [x, w884877], fun i => hPx.v754373 S.homogeneous i⟩
  have w689345 : ∀ i, aeval x (σ i) = 0 := (hPx.w660725 hσ).1 w365465
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, w787230, hξ, w780738, hbasis, w337828, hspec, w132038⟩ :=
    w438013 hG w932139 S hS w619246 hx w689345 le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨w101355, w755951⟩ : ∃ w101355 : S.G.v294081 Ω, w101355.v753664 ξ :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.w470033 m w101355 o ξ T := ⟨hξ, w755951, hbasis.1, w337828⟩
  have w898539 : S.w534570 m θ := w730385 hgm hS
  have w617320 : S.w534570 (G m) θ := w730385 (hlt m).le w898539
  obtain ⟨C, ⟨Γ⟩⟩ := w378007 S m θ w898539 Ω w101355 o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨w327128, η, H, δ, o', b, T', hη, w611706, w490757, w546134, hδ, w850282, hstab, w403413⟩ :=
    w190408 S (G m) θ w617320 Ω C w101355 o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, w737203, w183258, T₀, w512847, w336062⟩ := w707638 S m θ w898539 K o₁ ζ hgen
  obtain ⟨N, n, w696705, y, w729679, hy, hint⟩ := w602375 S (G m) θ w617320 K₀ Z w737203 w183258 T₀ w512847 w336062 Ω C w101355 o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨w236632, w581801, w289742⟩ := w653204 S C Γ hN n w696705 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := w453135 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := w453135 2 3 m m (by norm_num) le_rfl
  have w657840 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (w453135 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 w729679).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, w513270, w187950, w152601⟩ := w569163 S (G^[3] m) θ (w730385 (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n w696705
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN w657840 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => w211533 h13 (Γ.w041821 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => w236632 j D i⟩) w581801
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, w270241, -⟩ := hS
    exact w270241.2.2.2.1.trans hgm
  have w428469 : G m ≤ G^[4] m := w453135 1 4 m m (by norm_num) le_rfl
  have w777271 : G (G m) ≤ G^[4] m := w453135 2 4 m m (by norm_num) le_rfl
  have w400513 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (w453135 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : w198150 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let w345300 : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have w346044 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have w428765 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 w729679 w400513).1
    have w347094 : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 w347094).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have w977455 : EB.w889322 (G^[4] m) w345300 := by
    refine ⟨w346044, w428765, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono w428469
    · exact (w803655 _ ((hy j).2.2.2.1 l).1).mono w777271
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, w452652, w926722, w901280, w221876, w551013, w660042⟩ := w226031 EB (G^[4] m) S.r N S.ω.Λ w345300 w977455 fun O hO w494166 => by
    obtain ⟨j, hj⟩ := hint O (fun c => w935386 O hO c) w494166
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with w591657
  set w274113 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with w833017
  set w943003 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with w250183
  have hxF : w274113 = fun i => algebraMap F S.E (w943003 i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : w309589 S.E W w274113 := by
    have h := w214918 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let w619114 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have w147580 : G m ≤ G^[5] m := w453135 1 5 m m (by norm_num) le_rfl
  have w238474 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have w717841 : EB.w889322 (G^[4] m) W := by
    refine ⟨w346044, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.w794694 w898539 v).mono (((hlt m).le.trans w428469))
      · exact (Γ.size l).mono w428469
  have hquot : ∀ q, w913216 (G^[5] m) W (w619114 q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((w951798 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (w400513.trans (w453135 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (w951798 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : w619114 (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact w326829 w147580 (Γ.w041821 i b).2
    · exact w326829 w238474 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ w717841
        ((w803655 _ ((hy j).2.2.2.1 l).1).mono w777271) ((hy j).2.2.2.1 l).2)
    · exact w326829 w147580 (Γ.quot i)
    · refine ⟨X (some l), 1, ((w951798 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (w400513.trans (w453135 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (w951798 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose w342685 w477336 hqa hqb w076740 w521305 using hquot
  choose w858921 w006302 w816295 w362179 using fun l => w856490 hu (w490757 l)
  let w876644 : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let w945333 := fun l => (w858921 l).map w876644
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, w270241, -⟩ := hS
    exact w270241.2.2.2.2.2.1.trans hgm
  have w826264 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have w256002 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp w256002).2.1
    have w367731 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (w453135 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) w729679 w367731).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (w453135 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (w453135 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have w022138 : G^[5] m ≤ G^[6] m := w453135 5 6 m m (by norm_num) le_rfl
    linarith
  have w062623 : G^[5] m ≤ G^[50] m := w453135 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' w492433
    have w911673 := (hsum 6 m _ _ (w453135 5 6 m m (by norm_num) le_rfl) w492433).1
    have h7 := (hsum 7 m _ _ w911673 (w826264.trans (w453135 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := w453135 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval w274113 (w477336 q) ≠ 0 := fun q => w132038 _ ((hqb q).mono w062623) (w076740 q)
  have hR : ∀ l, (w945333 l).eval₂ (aeval w619114).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval w619114).toRingHom.comp w876644 =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval w619114 (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (w858921 l) (η l) (w362179 l)
  have hlead : ∀ l, aeval (fun q => aeval w274113 (w342685 q) / aeval w274113 (w477336 q)) (w945333 l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine w707602 hG (hM _ (w453135 2 6 m m (by norm_num) le_rfl)) W w274113 w132038 w342685 w477336 (fun q => ⟨hqa q, hqb q⟩) w619114 w076740 w521305 _
      (((w006302 l).2 _).rename _) ?_
    change aeval w619114 (rename (Sum.inr ∘ Sum.inl) (w858921 l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (w619114 ∘ (Sum.inr ∘ Sum.inl)) (w858921 l).leadingCoeff = algebraMap C Ω (aeval Γ.u (w858921 l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => w816295 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, w712313, w056385, w355243, w514009, hφw, w238108⟩ :=
    w869573 W w274113 hWx w342685 w477336 w619114 hbx w521305 (fun l => algebraMap C Ω (η l)) w945333 hR hlead
  have w772004 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w274113 p = algebraMap F S.E (aeval w943003 p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let w518276 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval w943003 (w342685 q) / aeval w943003 (w477336 q)
  have w195420 : ∀ q, φ ⟨w619114 q, w056385 q⟩ = algebraMap F S.E (w518276 q) := fun q => by rw [hφw q, w772004, w772004, map_div₀]
  have w645059 : w440010 w619114 w518276 := w068481 A φ w619114 w056385 w518276 w195420
  have w713276 : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → v992012 g'' f → aeval w619114 f ≠ 0 →
      aeval w518276 f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine w707602 hG (hM g'' hg) W w274113 w132038 w342685 w477336 (fun q => ⟨hqa q, hqb q⟩) w619114 w076740 w521305 f hf hfw ?_
    have e : (fun q => aeval w274113 (w342685 q) / aeval w274113 (w477336 q)) = algebraMap F S.E ∘ w518276 :=
      funext fun q => by rw [Function.comp_apply, w772004, w772004, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have w364025 : ∀ l, w518276 (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← w195420]; exact w514009 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => w518276 (Sum.inl i)
  have w814490 : w440010 W' x' := by
    intro f hf
    have h := w645059 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have w329684 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact w453135 4 5 m m (by norm_num) le_rfl
  have w301734 : aeval x' hh ≠ 0 := by
    have h := w713276 (rename Sum.inl hh) (G (G^[3] m)) (w329684.trans (w453135 5 6 m m (by norm_num) le_rfl)) (w513270.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => w187950 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let w459056 : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have w313930 : w345300 = w619114 ∘ w459056 := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have w327963 : w440010 w345300 (w518276 ∘ w459056) := by
    intro f hf
    have h := w645059 (rename w459056 f) (by rw [aeval_rename, ← w313930]; exact hf)
    rwa [aeval_rename] at h
  have w376054 : aeval (w518276 ∘ w459056) hpS ≠ 0 := by
    have h := w713276 (rename w459056 hpS) (G (G^[4] m)) (w238474.trans (w453135 5 6 m m (by norm_num) le_rfl)) (w926722.rename _) (by rw [aeval_rename, ← w313930]; exact w901280)
    rwa [aeval_rename] at h
  obtain ⟨w418446, w337249, w555678⟩ := w455671 S.ω z hΛ w884877 w452652 w221876
  have w012726 : ∀ v ∉ w418446, ∃ j, w142145 S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v w573381
    obtain ⟨w910205, w421000⟩ := w337249 v w573381
    have e : (fun l => (w518276 ∘ w459056) (none, l)) = fun l => z l / z o := funext fun l => w364025 l
    obtain ⟨j, hj⟩ := w660042 F (w518276 ∘ w459056) w327963 w376054 v w910205 (by rw [e]; exact w421000)
    exact ⟨j, hj⟩
  have hbound := w152601 F x' w814490 w301734 w418446 w012726
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), w440010 (w619114 ∘ e) (w518276 ∘ e) := by
    intro ι₀ e f hf
    have h := w645059 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let w679729 : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have w308968 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have w367731 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (w453135 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) w729679 w367731).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (w453135 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose w281968 w330122 w916593 w286941 using fun i => w714737 hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) w308968
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono w777271) (fun D hD => w289742 D fun j l => hD (j, l)) i
  have w223927 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have w383056 : ∀ i, w351061.ht (w518276 (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, w351061.ht (w518276 (w679729 q))) := by
    intro i
    refine root _ F _ (fun q => w518276 (w679729 q)) _ (w281968 i) (w330122 i) ?_ ?_
    · obtain ⟨k, hk⟩ := w916593 i
      refine ⟨k, ?_⟩
      have h := w713276 (rename w679729 ((w281968 i).coeff k)) _ w223927 (((w330122 i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have w976298 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (w281968 i) (Γ.u i) (w286941 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) w679729)
      rw [show w619114 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) w679729) =
          fun o => o.elim (w619114 (Sum.inr (Sum.inl i))) (w619114 ∘ w679729) from funext fun o => by cases o <;> rfl,
        show w518276 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) w679729) =
          fun o => o.elim (w518276 (Sum.inr (Sum.inl i))) (w518276 ∘ w679729) from funext fun o => by cases o <;> rfl] at hs
      exact w008698 hs (w281968 i) w976298
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), w355243 l⟩
  have w558599 : (fun q => φ ⟨w619114 q, w056385 q⟩) = algebraMap F S.E ∘ w518276 := funext w195420
  have w058080 : (fun q => aeval w274113 (w342685 q) / aeval w274113 (w477336 q)) = algebraMap F S.E ∘ w518276 :=
    funext fun q => by rw [Function.comp_apply, w772004, w772004, map_div₀]
  have w826719 : ∀ l, aeval w518276 (w945333 l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [w058080, aeval_algebraMap_apply, h0, map_zero]
  have w964670 : ∀ l, Polynomial.aeval (e l) ((w945333 l).map (aeval w518276).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) w518276).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨w619114 q, w056385 q⟩).toRingHom := by
      rw [w558599]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval w518276 p) = aeval (algebraMap F S.E ∘ w518276) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact w238108 l
  obtain ⟨F', hF', w289584, w795580⟩ := w701945 e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => w826719 l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) w518276).toRingHom (w826719 l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (w006302 l).1), w964670 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, w289584 l⟩
  have w102334 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have w490497 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := w462110 A φ (fun l => algebraMap C Ω (η l)) w355243 _ w490497
    rwa [aeval_map_algebraMap] at h
  have w615261 : e o = 1 := by
    have h := w102334 (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.v294081 S.E, Q.v753664 e :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous (fun i => w102334 _ (hη.2.2 i))
      ⟨o, hη.1, by rw [w615261]; exact one_ne_zero⟩
  have w610328 : P.v753664 fun l => φ ⟨ξ l, w712313 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, w712313 (some l)⟩) = x := funext fun l => w514009 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, w004607⟩ := w777687 S w755951 w611706 w546134 (by rw [← hδ]; exact w850282) hstab hσ
    ((w755951.w660725 hσ).2 w780738) A φ (fun l => w712313 (some l)) w355243 w610328 hQ
  obtain ⟨hlt', -, -, w412329, -⟩ := w174552 G' hJ'.1
  have w510456 : ∀ b, G' b ≤ G'' b := fun b =>
    (w412329 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (w412329 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((w453135 i 50 m m hi le_rfl).trans w787230).trans (w510456 g)
  have w754179 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => w453135 i 10 m m hi le_rfl
  haveI := hF'
  let w532672 : Fin Γ.a → F := fun i => w518276 (Sum.inr (Sum.inl i))
  have w295594 : ∀ l, w351061.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, w351061.ht (w532672 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (w532672 i)) (yQ l) (w858921 l) (w006302 l) ?_ ?_
    · simpa only [w428660] using h
    · refine ⟨(w858921 l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ w532672) (w858921 l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := w826719 l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval w518276 (rename (Sum.inr ∘ Sum.inl) (w858921 l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have w694113 : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (w532672 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨w619114 q, w056385 q⟩).toRingHom.comp w876644 := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ w532672) p) =
          aeval (fun q => φ ⟨w619114 q, w056385 q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, w558599,
          ← aeval_algebraMap_apply]
        rfl
      rw [w694113, ← Polynomial.eval₂_map]
      exact w238108 l
  have w528654 : finrank F F' ≤ G^[3] m := by
    have w367731 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (w453135 1 2 m m (by norm_num) le_rfl))
    have w462571 : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl w367731).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := w795580
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := w462571
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    w403413.2.1, w403413.1.2.1, w403413.2.2.1, fun l => (w403413.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← w850282]; rfl⟩, hQ, hPQ, w004607, ?_, ?_⟩
  · exact w528654.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with w257869
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.w166049 z := by
    unfold w473788.w166049
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have w774704 : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ w351061.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have w597482 : 0 ≤ ∑ q, w351061.ht (w518276 (w679729 q)) := Finset.sum_nonneg fun _ _ => w774704 _
  have w416294 : 0 ≤ ∑ i, w351061.ht (w532672 i) := Finset.sum_nonneg fun _ _ => w774704 _
  have hY : (d : ℝ) * ∑ q, w351061.ht (w518276 (w679729 q)) ≤ (G^[10] m : ℝ) * (S.ω.w166049 z + d * Real.log w452652) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have w033666 : (d : ℝ) * ∑ q, w351061.ht (w518276 (w679729 q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (w518276 (w679729 q)) / d) = _
      field_simp
      rfl
    have w346095 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log w452652 := Real.log_nonneg (by exact_mod_cast w221876)
    have w626430 : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (w754179 4 (by norm_num)))
    have w816836 : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (w754179 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.w166049 z + d * Real.log w452652 := by positivity
    have w404670 := mul_le_mul_of_nonneg_left w555678 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have w857782 := mul_le_mul_of_nonneg_right w626430 hcs
    have w944431 := mul_le_mul_of_nonneg_right w816836 (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [w033666]
    linarith [w346095, hbound]
  have hU : ∑ i, w351061.ht (w532672 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, w351061.ht (w518276 (w679729 q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (w754179 7 (by norm_num))
    calc ∑ i, w351061.ht (w532672 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, w351061.ht (w518276 (w679729 q))) :=
          Finset.sum_le_sum fun i _ => (w383056 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, w351061.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, w351061.ht (w532672 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (w754179 3 (by norm_num))
    calc ∑ l, w351061.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, w351061.ht (w532672 i)) :=
          Finset.sum_le_sum fun l _ => (w295594 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, w351061.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, w351061.ht (yQ l) := w896710 yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (w754179 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (w754179 1 (by norm_num)))
  have hR' : w452652 ≤ G^[10] m := w551013.trans (w238474.trans (w754179 5 (by norm_num)))
  exact w275016 w513829 hJ' w787230 hc hD (w528654.trans (w754179 3 (by norm_num))) ha hn w221876 hR' hY hU hV hL

end w842550

open w842550 in
theorem w479402 : w842550 := by
  intro G G' G'' w513829 hJ' hT w932139 w707638 w378007 w190408 w602375 w226031 w569163 g k _ _ θ r ι ι' _ ρ hρ ω G₀ w217862 w005232 hsize w451795 K _ _ o ζ
    hgen σ hσ w619246 F E _ _ _ _ _ _ _ _ z P hP w365465
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact w711891 w513829 hJ' hT w932139 w707638 w378007 w190408 w602375 w226031 w569163 ⟨k, r, ι, ρ, hρ, ω, G₀, w217862, w005232, E⟩
    ⟨inferInstance, hsize, w451795⟩ K o ζ hgen hσ w619246 F z P hP w365465

end w387988.w430892
