import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

namespace w071127

open Filter Topology Metric

theorem v708928 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : w541206.w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w541206.w569116.map, w541206.w569116.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : v296206 R g n)
    (ρ : R →+* R') (p : v185394 n) : (M.map ρ).v493246 p = ρ (M.v493246 p) := by
  rcases p with p | q <;> rfl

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

theorem w246194 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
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

theorem w158311 (G : w987144) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (w644929 : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (w763186 : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (w138681 : ∀ a, G.ι (ιS (w644929 a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS w763186) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (w644929 a) = ρ (u ^ N) a) ∧ E u w763186 = u := by
  refine w264888 (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine w607560 ?_
    rw [← hE (w644929 a)]
    exact w138681 a
  · refine w607560 ?_
    rw [← hE w763186]
    exact hs

end w071127

theorem w071127 : w434299 := by
  intro w686596 G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM w138681 hD w547519 hiso
  classical
  have cells := w686596.cells
  have w459411 := w686596.w158682
  have w384032 := cells.w930249.w814691
  have w802107 := cells.w930249.generate
  have w473844 := cells.w930249.w700253
  have w740289 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w730030 := (w384032 G.O g D.tow569116 hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have w297402 : (D.tow569116.map G.O.subtype).v225906 := w730030.1
  have w194296 : (D.tow569116.map G.O.subtype).v645707 := w730030.2.2.1 w547519
  have w315479 : (M.tow569116.map ρ').v225906 := ((w384032 R g M.tow569116 hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := w686596.w422984 G.K g (M.tow569116.map ρ') (D.tow569116.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 w194296.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (w541206.w740608 g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : w541206.w569116 S g := M.tow569116.map w644929
  have w841912 : C₀.v225906 := ((w384032 R g M.tow569116 hM.1).2.2.2.2.2.1 S w644929).1
  have w005335 : C₀.map ιS = M.tow569116.map ρ' := by
    simp only [C₀, w071127.v708928, w100184]
  have w404613 : ∀ j w, (D.tow569116.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (w802107 G.K S.toSubring g (D.tow569116.map G.O.subtype) hg
      (w071127.w545887 S _ w740289) w297402).2 w194296 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨w926046, w783835, w832715, -, -⟩ :=
    (w384032 G.K g (D.tow569116.map G.O.subtype) w297402).2.2.2.2.2.2 S ιS w538486
      (fun j w => ⟨⟨_, w404613 j w⟩, rfl⟩)
  obtain ⟨Φ₀, w946323⟩ := hT S ιS C₀ w926046 μ₀ w538486
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (w071127.w246194 S _ w740289) w841912 w783835 w005335 w832715 hμ₀
  obtain ⟨Φ', w312562, w700779⟩ := (((w473844 S).2 μ₀).2 Φ₀ w946323.1).2.2.1 G.K ιS
  have w568057 : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have w855543 : (M.tow569116.map ρ').v463352 (D.tow569116.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((w384032 S g C₀ w841912).2.2.2.2.2.1 G.K ιS).2.2.2.2 w926046 μ₀ Φ₀ Φ' w783835 w946323 w312562 w700779
    rw [w005335, w832715, w568057] at H
    exact H
  have w076390 : Φ' = Φ := (cells.w793905 G.K g (M.tow569116.map ρ') (G.s ^ e) w315479).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 w740289) w855543 hiso.1
  have w167635 : ∀ i, ∃! p' : ℕ → S, w494574.w884527 w926046 p' ∧
      ∀ j, (w644929 ∘ M.val i) j = w494574.v080867 p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((w459411 R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S w644929).1
    exact (((w459411 S g C₀ w841912).2 (w644929 ∘ M.val i) hp).2.2.2.2.2 w926046 μ₀ Φ₀ w783835 w946323).1
  choose w165243 w710571 _ using w167635
  let D₀ : v296206 S g n := ⟨w926046, w165243⟩
  have w483853 : ∀ i, ιS ∘ w165243 i = G.O.subtype ∘ D.val i := by
    intro i
    have w859421 := (((w459411 R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((w459411 G.K g (M.tow569116.map ρ') w315479).2 (ρ' ∘ M.val i) w859421).2.2.2.2.2
      (D.tow569116.map G.O.subtype) (G.s ^ e) Φ w297402 hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((w459411 S g w926046 w783835).2 (w165243 i) (w710571 i).1).2.2.2.2.1 G.K ιS).1
      rwa [w832715] at h
    · intro j
      have h1 := (w710571 i).2 j
      have h2 := (((w459411 S g w926046 w783835).2 (w165243 i) (w710571 i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← w076390, ← w005335]
      show ρ' (M.val i j) = w494574.v080867 (ιS ∘ w165243 i) (Φ' ((C₀.f j).map ιS))
      rw [w700779, h2, ← h1]
      rfl
    · exact (((w459411 G.O g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have w023342 : ∀ p, ((D₀.v493246 p : S) : G.K) = ((D.v493246 p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => w541206.w569116.c K j w) w832715
    · exact congrFun (w483853 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := w686596.w595323 G S w206184
  obtain ⟨r₁, hr₁, hr₁'⟩ := w071127.w158311 G t w644929 ιS E ρ N (w763186 : S)
    (fun a => (hE a).2.1) (fun a => w138681 a) G.coord
  set r := min r₀ r₁
  have w967578 : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have w382363 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp w644929 = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact w071127.w778059 ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have w036682 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.tow569116.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, w071127.v708928, w382363 u hu]
  have w905690 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (w763186 : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let w036334 := fun u : ℂ => ((w473844 S).2 μ₀).2 Φ₀ w946323.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → v296206 ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (w036334 u).choose
  have w473837 : w926046.w658876 = D.w658876 := congrArg w541206.w569116.w658876 w832715
  refine ⟨M', ⟨hN, r, w967578, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.v493246 p : S).1 ∈ G.O := by rw [w023342]; exact (D.v493246 p).2
    refine (((hE (D₀.v493246 p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, w071127.w919503, Function.update_self]
      exact congrArg G.ev (Subtype.ext (w023342 p).symm)
    · simp only [M', hu, ↓reduceIte, w071127.w919503, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((w384032 G.O g D.tow569116 hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((w459411 G.O g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨w473837, ((w384032 S g w926046 w783835).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((w459411 S g w926046 w783835).2 (w165243 i) (w710571 i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((w036334 u).choose ((M.tow569116.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← w036682 u hu]
    show ((w036334 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(w036334 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (w036334 u).choose_spec
    have H := ((w384032 S g C₀ w841912).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 w926046 μ₀ Φ₀ (w036334 u).choose w783835 w946323
      hspec.1 hspec.2
    have w107972 : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        w494574.v080867 (E u ∘ w165243 i) ((w036334 u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (w710571 i).2 j
      have h2 := (((w459411 S g w926046 w783835).2 (w165243 i) (w710571 i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← w382363 u hu']
      rfl
    have w262958 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) w763186 = u := Units.ext (w905690 u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (w036334 u).choose = w960718 at H w107972 ⊢
    rw [w262958, w036682 u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      w494574.v080867 (E u ∘ w165243 i) (w960718 ((M.tow569116.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← w036682 u hu']
    exact w107972 i j

end w439130.w705092.w494574.w209264
