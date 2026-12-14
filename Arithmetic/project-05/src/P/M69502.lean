module
public import P.M64887
public import P.M87027
public import P.M86623
public import P.M63108
public import P.M70351
public import P.M45221
public import P.M54019

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial Module w328444
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem w349858 [CharZero k] (w421624 : w883088) (hρ : v178736 ρ)
    {ω : w473788 ρ} (G : ω.w606158) (hω : ω.v862333) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : v178736 σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.v294081 E} (hP : P.v753664 fun l => algebraMap F E (z l))
    (hs : (v243971 (w911782 (v115311 σ) ω) (v220501 k σ)).w733592 fun j => algebraMap F E (w335257 z (w550701 σ) j)) :
    ∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ := by
  classical
  obtain ⟨o', K, _, _, ξ, w827815, w566698, w911852, hadj, w339470, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = v382616 (v115311 σ) r p := ⟨_, ((v382616 (v115311 σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, w122053⟩ := w699316 (S := v115311 σ) w827815
  simp only [Equiv.symm_apply_apply] at hnone w122053
  subst hnone
  have w901032 : ∀ i, aeval ξ (eqns (S := v115311 σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using w339470 (Sum.inl i)
  have w734168 : ∀ i, aeval ξ (v220501 k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using w339470 (Sum.inr (o, i))
  set ω' := v243971 (w911782 (v115311 σ) ω) (v220501 k σ) with w399353
  have w660186 : ω'.w402805 (v382616 (v115311 σ) r (o, none)) ξ :=
    ⟨w827815, w911852, fun i => by simpa [aeval_map_algebraMap] using w339470 i⟩
  obtain ⟨m, e, he⟩ := w838961 (w358337 _ (w411672 hω)) w660186 hadj hpos hrank
  have w908846 : ∀ s : v115311 σ, ξ (v382616 (v115311 σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := w049327 w901032 o s
    simp only [w911852, one_pow] at h0 h1 h2
    set cs := ξ (v382616 (v115311 σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.v080867 (w945867 (v115311 σ) ω.g (.inr (s, 0))) (v382616 (v115311 σ) r (o, none)) ξ D =
        ξ (v382616 (v115311 σ) r (o, some (s, 1))) * D cs := fun D => w895712 ω s 0 o w911852 (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.v080867 (w945867 (v115311 σ) ω.g (.inr (s, 1))) (v382616 (v115311 σ) r (o, none)) ξ D =
        -(ξ (v382616 (v115311 σ) r (o, some (s, 3))) * cs) * (ξ (v382616 (v115311 σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (w895712 ω s 1 o w911852 (D.restrictScalars k)).trans ?_
      have hu : ξ (v382616 (v115311 σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [v952775, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (v382616 (v115311 σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := w945867 (v115311 σ) ω.g (.inr (s, 0))
    set w674330 := w945867 (v115311 σ) ω.g (.inr (s, 1))
    set w356495 := ξ (v382616 (v115311 σ) r (o, some (s, 3)))
    set lam := -(w356495 * cs) with w605702
    have hds : ξ (v382616 (v115311 σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : w356495 ≠ 0 := fun h => by simp [w356495, h] at h2
    have w502249 : ∀ j, algebraMap E K (e j w674330) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have w918091 := congrFun hD i0
      have w860464 := congrFun hD w674330
      simp only at w918091 w860464
      rw [← w918091, ← w860464, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j w674330) / algebraMap E K (e j i0) := by
          rw [w502249 j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have w239942 : lam - 1 = -w356495 := by linear_combination (-w356495) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [w239942, w605702, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.v080867 i0 (v382616 (v115311 σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := w671996.w832477 hD0
      have w795580 := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs w795580))
  have w342630 : ∀ κ : w408743 (v115311 σ), ξ (v382616 (v115311 σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [w911852]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := w049327 w901032 o s
      simp only [w911852, one_pow] at h0 h1 h2
      have hc := w908846 s
      have hds : ξ (v382616 (v115311 σ) r (o, some (s, 1))) = (ξ (v382616 (v115311 σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (v382616 (v115311 σ) r (o, some (s, 2))) = 1 - ξ (v382616 (v115311 σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (v382616 (v115311 σ) r (o, some (s, 3))) = (ξ (v382616 (v115311 σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set w868489 : Fin (r + 1) → K := fun l => ξ (v382616 (v115311 σ) r (l, none)) with w140337
  have w685274 : IntermediateField.adjoin E (Set.range w868489) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = v382616 (v115311 σ) r p := ⟨_, ((v382616 (v115311 σ) r).apply_symm_apply j).symm⟩
    rw [w162934 w901032 w911852 l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (w342630 κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have w080462 : ω.w402805 o w868489 := ⟨w122053, w911852, fun i => by
    have := w901032 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, w140337] using this⟩
  have w536946 : w405644 (fun (D : Derivation E K K) a => ω.v080867 a o w868489 D) fun _ => True := by
    refine ⟨m, fun j a => e j (w945867 (v115311 σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (w945867 (v115311 σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.v080867 a (v382616 (v115311 σ) r (o, none)) ξ D) = fun a => ω.v080867 a o w868489 D := by
      intro D
      funext a
      exact w663781 ω a o w911852 D
    have w477261 : Submodule.span K (Set.range fun j a => algebraMap E K (e j (w945867 (v115311 σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [w477261]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, w943557⟩ : ∃ Ξ : G.v294081 K, Ξ.v753664 w868489 :=
    w473788.v294081.w345183 (ω := ω) hρ w080462.2.2 ⟨o, w122053, by rw [w080462.2.1]; exact one_ne_zero⟩
  have hsub := w421624 k r ι ρ hρ ω G hω E K o w868489 Ξ w080462 w943557 w685274 w536946
  have w884877 : algebraMap F E (z o) ≠ 0 := by simpa [w335257, v821038] using w566698
  have hP1 : P.v753664 fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero w884877) using 1
    funext l
    simp [div_eq_inv_mul]
  have w477194 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval w868489 q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => v382616 (v115311 σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, w335257, v821038, Function.comp_def] using this
  have w220305 : Ξ.w440010 E P :=
    (w473788.v294081.w486827 w943557 hP1 w080462.2.1 (div_self w884877)).2 w477194
  have w568858 : ∀ s, ξ (v382616 (v115311 σ) r (o, some (s, 0))) = algebraMap F K (w550701 σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (w908846 s)
    have := hspec (X (v382616 (v115311 σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have w652983 : algebraMap F E (z o) ≠ 0 := w884877
    simp [w335257, v821038, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have w534466 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (w943557.w660725 hσ).2 fun i => w086610 σ ξ o w911852 w568858 w734168 i
  let H : AddSubgroup (G.v294081 E) :=
    { carrier := {b | Ξ.w440010 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact w220305
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha w220305 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P w220305 ha w220305
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have w512847 := w755552 (E := E) w685274 hpos
    set Z := zeroLocus E (RingHom.ker (aeval w868489 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with w508491
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval w868489 q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.v294081 E, p.v753664 x ∧ Ξ.w440010 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [w140337, w911852])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.v294081 E, p.v753664 x :=
        w473788.v294081.w345183 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval w868489 (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact w080462.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, w122053, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (w473788.v294081.w486827 w943557 hp w080462.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt w167635 using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := w167635 x hx
      obtain ⟨hpy, -, hyo⟩ := w167635 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.w317189 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have w615448 : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (w167635 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := w512847.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, w615448 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', w681963⟩ := hσ i
    have := (hb : Ξ.w440010 E (P + b)) (map (algebraMap F E) (σ i)) e' (w681963.map _)
      (by rw [aeval_map_algebraMap]; exact w534466 i)
    rwa [aeval_map_algebraMap] at this

end w387988.w430892.w064250
