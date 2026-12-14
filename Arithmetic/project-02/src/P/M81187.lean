import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w180750

theorem v708928 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map, w569116.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem w753714 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : w569116 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem w545887 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem w246194 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem w607560 {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem w264888 {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem w778059 {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end w180750

theorem w180750 : w615453 := by
  intro cells w474288 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC w138681 hD w547519 hiso
  classical
  have w384032 := cells.w930249.w814691
  have w802107 := cells.w930249.generate
  have w473844 := cells.w930249.w700253
  have w740289 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w730030 := (w384032 G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have w297402 : (D.map G.O.subtype).v225906 := w730030.1
  have w194296 : (D.map G.O.subtype).v645707 := w730030.2.2.1 w547519
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso w194296.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (w740608 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have w206184 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have w753317 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have w821683 : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have w538486 : Function.Injective ιS := Subtype.val_injective
  let w644929 : R →+* S := ρ'.codRestrict S w753317
  have w100184 : ιS.comp w644929 = ρ' := by ext x; rfl
  let w763186 : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, w821683⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := w763186 ^ e
  have w535481 : Units.map (ιS : S →* G.K) w763186 = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← w535481, ← map_zpow]
    rfl
  let C₀ : w569116 S g := C.map w644929
  have w841912 : C₀.v225906 := ((w384032 R g C hC).2.2.2.2.2.1 S w644929).1
  have w005335 : C₀.map ιS = C.map ρ' := by
    simp only [C₀, w180750.v708928, w100184]
  have w404613 : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (w802107 G.K S.toSubring g (D.map G.O.subtype) hg
      (w180750.w545887 S _ w740289) w297402).2 w194296 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, w783835, w832715, -, -⟩ := (w384032 G.K g (D.map G.O.subtype) w297402).2.2.2.2.2.2 S ιS w538486
    (fun j w => ⟨⟨_, w404613 j w⟩, rfl⟩)
  obtain ⟨Φ₀, w946323⟩ := hT S ιS C₀ D₀ μ₀ w538486
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (w180750.w246194 S _ w740289) w841912 w783835 w005335 w832715 hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S w206184
  have w732136 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (w644929 a) = ρ (u ^ N) a) ∧ E u (w763186 : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine w180750.w607560 ?_
      rw [← (hE (w644929 a)).2.1]
      exact w138681 a
    · refine w180750.w607560 ?_
      rw [← (hE (w763186 : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := w180750.w264888 w732136
  have w036682 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp w644929 = ρ (u ^ N) :=
      w180750.w778059 ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, w180750.v708928, hh]
  have w905690 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (w763186 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have w967578 : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let w036334 := fun u : ℂ => ((w473844 S).2 μ₀).2 Φ₀ w946323.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → w569116 ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (w036334 u).choose
  have w473837 : D₀.w658876 = D.w658876 := congrArg w569116.w658876 w832715
  have w643909 : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => w569116.c K j w) w832715
  refine ⟨C', ⟨hN, r, w967578, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [w643909]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, w180750.w753714, Function.update_self]
      exact congrArg G.ev (Subtype.ext (w643909 j w).symm)
    · simp only [C', hu, ↓reduceIte, w180750.w753714, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((w384032 G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨w473837, ((w384032 S g D₀ w783835).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← w036682 u hu]
    show ((w036334 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(w036334 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (w036334 u).choose_spec
    have H := ((w384032 S g C₀ w841912).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (w036334 u).choose w783835 w946323
      hspec.1 hspec.2
    have w262958 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) w763186 = u := Units.ext (w905690 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (w036334 u).choose = w960718 at H ⊢
    rw [w262958, w036682 u hu'] at H
    exact H

end w439130.w705092.w541206.w676963
