module
public import P.M96793
public import P.M87886
public import P.M04444
public import P.M26876
public import P.M47922
public import P.M94570
public import P.M04124
public import P.M88394
public import P.M07644
public import P.M72605
public import P.M69208
public import P.M47618
public import P.M48481
public import P.M84743
import P.M19194
import P.M56140
import P.M71365
import P.M16151
public import P.M98915
public import P.M60912
public import P.M32329
public import P.M26918
public import P.M27052

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

section Helpers

private theorem w262538 (w : ℕ → ℕ) (j m : ℕ) : m ≤ (w618655.w762873 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem w299104 : w430892.w210560 := by
  classical
  intro G G' w513829 w080602 w936943 w617340 g k _ _ θ r w316707 _ ρ hhom ω w217862 hω hD F _ _ _ z w970267 hint hns
  have w058356 := hD.w387973
  have w864562 : w439130.V.w618655.w767388 G := w513829.1
  have hL : w439130.V.w618655.v074912.v602443 G := w080602 G fun _ => le_rfl
  have w912555 := hL.norm
  have w542762 := hL.v508129
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [w441119 F]
  obtain ⟨o, w122053, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have w027490 : z' o = 1 := by simp [hz', hc, ho]
  have w827268 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.w166049 z = ω.w166049 z' := (ω.w288797 z hc0).symm
  have w591249 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.v526583 c z
    rw [w970267 i, mul_zero] at h
    rw [← h]
    congr 1
  have w862942 : ¬ ω.w733592 fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.w616305 _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, w319823, hB₀, w724785, w619750, hP⟩ := w498024 w058356 F z' o w027490
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have w741078 : none ∉ T₀ := by simp [hT₀]
  have w313140 : some o ∉ T₀ := by simp [hT₀]
  have w463659 : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, w528699, hj, w131492, hxs, hbs, w691115, hex⟩ :=
    w618655.w192549 w319823 (fun i _ => hB₀ i) (w618655.w394852 G)
  set m := (w618655.w762873 (w618655.w394852 G))^[j] (w618655.w988167 g)
  have w840286 : r + 1 ≤ g := w058356.w849612
  have w672386 : w618655.w988167 g ≤ m := w262538 _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold w618655.w988167; nlinarith) w672386
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := w429341 w513829 g (finrank ℚ F) j (by omega)
  have w894881 : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (w131492 h)
  have w239113 : ¬ w439130.V.w618655.w536890 (G (w618655.w294428 G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold w618655.w394852; omega))
  have w058347 :
      ¬ w439130.V.w618655.w536890 (G (max (w618655.w673006 m) (G (w618655.w673006 m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold w618655.w394852; omega))
  rw [w827268, hbc]
  have w022212 : 0 ≤ (G' g : ℝ) * ω.w166049 z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.w522358 z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := w618655.w352093 w542762 hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have w083233 : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        w439130.V.w618655.w300917 G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (w439130.V.w618655.w300917 G' g (finrank ℚ F) : ℝ) := by exact_mod_cast w083233
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left w022212
  obtain ⟨w, hw0, w738511, hw⟩ := w499480 T w528699 x hxs
  have w162378 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := w628184 (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (w894881 none w741078)
      rw [w691115 none w741078, w619750, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (w894881 _ w313140)
    rw [w691115 _ w313140, w724785, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, w309702, hind⟩ := w231193 T w528699 x w hw0 w738511 hw
  have w277923 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [w162378]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      w439130.V.w618655.v992012 (w618655.w673006 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh w713276
    refine w618655.w382034 w912555 w542762 w936943 hxs
      (fun i hi => (hbs i hi).mono (w618655.w046375 m)) (hcard.trans (w618655.w046375 m)) _
      hspec ?_ ?_ w058347 h hh ?_
    · convert w309702 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert w713276 <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [w277923]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, w068361, w654995, w070465⟩ :=
    w745017 (k := k) T w528699 x hxs w hw0 w738511 hw some o hwo hgen
  have w064593 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, w840748⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [w294349 θ q x rfl, w840748]
      exact w591249 i
    have w547309 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra w713276
      exact hnew q (hq.mono (hgm.trans (w618655.w046375 m))) w713276 hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (w809924 θ q) := by
          rw [comp_aeval_apply, w840748]
          exact congrArg (fun y => aeval y (ρ i)) (funext w654995)
      _ = 0 := by
          refine (w294349 θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) w277923).symm.trans ?_
          convert w547309 <;> exact Subsingleton.elim _ _
  have w512847 : ω.w402805 Z.o Z.ξ := ⟨by rw [w068361]; exact w122053, Z.one, w064593⟩
  have w477261 := ω.w132663 w217862 Z w512847
  obtain ⟨I₀, hI₀⟩ := w379107 _ w477261
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I / Z.v015178 (fun a i => Z.v489398 ω.w387973 a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := w430892.w515647 w864562 hL w617340 ω hD z' o w027490 w122053 T w528699 x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 w738511 hw w162378 Z e ν
      w068361 w654995 w070465 w064593 I₀ hI₀ hnew halg w239113
    have w784412 : (w321453 G m : ℝ) ≤ G' g := by exact_mod_cast w129655 w513829 g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right w784412 (ω.w522358 z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (w473788.w693411 w226801 ω hω w058356 z' o w027490 w122053 T w528699 x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 w738511 hw w162378
      Z e ν w068361 w654995 w070465 w064593 I₀ hI₀ hnew halg) w862942

end w387988.w430892
