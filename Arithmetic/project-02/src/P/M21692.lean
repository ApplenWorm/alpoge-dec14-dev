module
public import P.M35521
public import P.M71573
public import P.M53249
public import P.M41602

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

theorem w813183 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem w381020 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem w542576 {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem w929763 {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    w807636 e la ∈ R.W ∧ R.v711957 (w807636 e la) = w807636 (fun a => R.v711957 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.v711957 (m : L) = m := fun m => by
    have h := R.w508530 (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold w807636
  rw [R.w540089 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.w307955 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] {sp : v921748 k L → v921748 w091031 w084172} {A : w385141 k L} {s : Fin 3 → L}

theorem w300617.w454870 (w217862 : R.w300617 sp) {f : L} (hf : f ∈ w169090 A) {P : v921748 k L}
    (hP : w279540 (A.mapDomain sp) (R.v711957 f) (sp P)) : w279540 A f P := by
  have h0 : R.v711957 f ≠ 0 := hP.v915263
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (w788324 w029106).2 (w217862.w338508 hf h0 ((w788324 h0).1 hP))

theorem w300617.w472561 (w217862 : R.w300617 sp) (hs : ∀ i, s i ∈ w169090 A)
    (hW : ∀ i, s i ∈ R.W) (hc : w449565 (A.mapDomain sp) fun i => R.v711957 (s i)) :
    w449565 A s ∧ w949413 s ∈ R.W ∧ R.v711957 (w125730 s) = w125730 (fun i => R.v711957 (s i)) ∧
      R.v711957 (w949413 s) = w949413 (fun i => R.v711957 (s i)) ∧
      R.w012146 (w125730 s) fun j : Fin (finrank k⟮w125730 s⟯ L) => w949413 s ^ (j : ℕ) := by
  have hc0 := hc.v915263
  have h0 : R.v055553 (s 0) = 1 := R.w275686.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.w690201 (hW 1) h0
  obtain ⟨w072924, hyr⟩ := R.w690201 (hW 2) h0
  have w319234 : R.v711957 (w125730 s) = w125730 fun i => R.v711957 (s i) := hxr
  have w336537 : w125730 s ∈ R.W := hxW
  have w515876 : w949413 s ∈ R.W := w072924
  have w198820 : R.v711957 (w949413 s) = w949413 fun i => R.v711957 (s i) := hyr
  have w713276 : ∀ i, R.v711957 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have w559697 : ∀ P, w279540 A (s 0) P ∨ w279540 A (s 1) P := fun P =>
    (hc.free (sp P)).imp (w217862.w454870 (hs 0)) (w217862.w454870 (hs 1))
  have w592256 : Transcendental w091031 (R.v711957 (w125730 s)) := w319234 ▸ hc.transcendental
  have w453312 : R.w595652 (w125730 s) := by
    refine ⟨w336537, w592256, ?_⟩
    have h1 := hc.v596929
    have h2 : ((w269440 k (s 1 / s 0))⁻).degree = finrank k⟮w125730 s⟯ L :=
      w674317 (w133170 w592256)
    rw [w227921 (hs 0) (hs 1) (w713276 0 hc0.1) (w713276 1 hc0.2) w559697, map_add, w559978, zero_add] at h2
    rw [v358790, ← w319234] at h1
    exact_mod_cast h1.trans h2
  have hfr := w453312.w320792 w515876 (by rw [w319234, w198820]; exact hc.w477668)
  refine ⟨⟨hs, w559697, w133170 w592256, ?_⟩, w515876, w319234, w198820, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮w125730 s⟯ (Set.range fun j : Fin (finrank k⟮w125730 s⟯ L) =>
      w949413 s ^ (j : ℕ)) := by
    rw [hfr.w455334]
    trivial
  have hle : k⟮w125730 s⟯ ≤ adjoin k {w125730 s, w949413 s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem w300617.w261430 [CharZero k] (w217862 : R.w300617 sp)
    (hs : ∀ i, s i ∈ w169090 A) (hW : ∀ i, s i ∈ R.W) {w929335 : w091031[X][Y]}
    (hc : w788771 (A.mapDomain sp) (fun i => R.v711957 (s i)) w929335) :
    ∃ G : R.w946951[X][Y], w788771 A s (G.map (mapRingHom (algebraMap R.w946951 k))) ∧
      G.map (mapRingHom R.w978319) = w929335 ∧ R.v967289 (w125730 s) ∧
      R.v055553 (aevalAeval (w125730 s) (w949413 s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, w072924, hxr, hyr, hfr⟩ := w217862.w472561 hs hW hc.tow449565
  have w795580 : (w929335.natDegree : ℤ) = A.degree := by rw [hc.v416253, v358790]
  have hpos := hc.w284285.v708298
  obtain ⟨w400965, w736210⟩ := hch.w926467 (by rw [← w795580, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : w400965.natDegree = finrank k⟮w125730 s⟯ L := w736210.w284285.natDegree_eq
  have w295639 : w400965.Monic := w736210.w284285.monic
  rw [← hn] at hfr
  have hq := w542576 w295639
  have hqW : aevalAeval (w125730 s) (w949413 s) (X ^ w400965.natDegree - w400965) ∈ R.W := by
    rw [map_sub, w736210.w284285.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem w072924 _
  have hqc := (hfr.w798722 hq).1 hqW
  have hc0 : ∀ j i, (w400965.coeff j).coeff i ∈ R.w946951 := fun j i => by
    have h : w400965 = X ^ w400965.natDegree - (X ^ w400965.natDegree - w400965) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := w504941 hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.w946951 k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have w723505 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ w295639)
  have w944467 : G.natDegree = w400965.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have w000881 : aevalAeval (w125730 s) (w949413 s) G = aevalAeval (w125730 s) (w949413 s) w400965 := by
    rw [← hG, w813183]
  have hxW := hfr.w712338.mem
  have hres := R.w296701 hxW w072924 G
  have w075897 : G.map (mapRingHom R.w978319) = w929335 := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.w284285.monic (w723505.map _) ?_ ?_
    · rw [← hc.w284285.w316870, ← hxr, ← hyr, ← hres.2, w000881, w736210.w284285.aeval_eq_zero]
      simp
    · rw [w723505.natDegree_map, w944467, hn, hc.w284285.natDegree_eq, ← hxr, hfr.w712338.finrank_eq]
  refine ⟨G, hG ▸ w736210, w075897, hfr.w712338.v965016 w736210.w346957 (hxr ▸ hc.w346957), ?_⟩
  refine R.w275686.1 ?_
  rw [(R.w296701 hxW w072924 (derivative G)).2, ← derivative_map, w075897, hxr, hyr]
  exact hc.w284285.w417036.2 hc.w346957

theorem w300617.w498540 (w217862 : R.w300617 sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.w946951[X][Y]} (hG : w788771 A s (G.map (mapRingHom (algebraMap R.w946951 k))))
    (hc : w788771 (A.mapDomain sp) (fun i => R.v711957 (s i)) (G.map (mapRingHom R.w978319))) {P : v921748 k L}
    (hP : w966096 (w125730 fun i => R.v711957 (s i)) (w949413 fun i => R.v711957 (s i))
      (G.map (mapRingHom R.w978319)) (sp P)) :
    w966096 (w125730 s) (w949413 s) (G.map (mapRingHom (algebraMap R.w946951 k))) P := by
  have hc0 := hc.v915263
  have h0 : R.v055553 (s 0) = 1 := R.w275686.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.w690201 (hW 1) h0
  obtain ⟨w072924, hyr⟩ := R.w690201 (hW 2) h0
  have w336537 : w125730 s ∈ R.W := hxW
  have w515876 : w949413 s ∈ R.W := w072924
  have w319234 : R.v711957 (w125730 s) = w125730 fun i => R.v711957 (s i) := hxr
  have w198820 : R.v711957 (w949413 s) = w949413 fun i => R.v711957 (s i) := hyr
  have w650543 : (G.map (mapRingHom R.w978319)).natDegree =
      (G.map (mapRingHom (algebraMap R.w946951 k))).natDegree := by
    have h1 := hc.v416253
    rw [v358790] at h1
    exact_mod_cast h1.trans hG.v416253.symm
  have w197245 := R.w296701 w336537 w515876 (derivative G)
  have hres : R.v711957 (w984198 s (G.map (mapRingHom (algebraMap R.w946951 k)))) =
      w984198 (fun i => R.v711957 (s i)) (G.map (mapRingHom R.w978319)) := by
    unfold w984198
    rw [derivative_map, w813183, R.w307955 (pow_mem (hW 0) _) w197245.1, R.w953031,
      w197245.2, derivative_map, w650543, w319234, w198820]
  rw [← hG.w476935]
  rw [← hc.w476935] at hP
  refine w217862.w454870 hG.w600727 ?_
  rw [hres, Finsupp.mapDomain_smul, ← w650543]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem w300617.w167386 [CharZero k] (w217862 : R.w300617 sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ w169090 A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {w929335 : w091031[X][Y]}
    (hc : w788771 (A.mapDomain sp) (fun i => R.v711957 (algebraMap K L (s i))) w929335) :
    ∃ G : F[X][Y], w788771 A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.w593247 (algebraMap F k ((G.coeff j).coeff i)) = (w929335.coeff j).coeff i) ∧
      (R.w012146 (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.v967289 (algebraMap K L (s 1 / s 0)) ∧
      R.v055553 (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, w075897, hprim, w573381⟩ := w217862.w261430 hs hW hc
  obtain ⟨-, w072924, -, -, hfr⟩ := w217862.w472561 hs hW hc.tow449565
  obtain ⟨w239167, w654377⟩ : ∃ w239167, G.map (mapRingHom (algebraMap R.w946951 k)) = w239167 := ⟨_, rfl⟩
  rw [w654377] at hG
  have hx : algebraMap K L (s 1 / s 0) = w125730 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = w949413 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have w295639 : w239167.Monic := hG.w284285.monic
  have w618899 : w309741 (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) w239167 := by
    rw [hx, hy]
    exact hG.w284285
  have w511102 : R.w012146 (algebraMap K L (s 1 / s 0))
      fun j : Fin w239167.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.w284285.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := w511102.w269134 F (w542576 w295639)
    (f := (s 2 / s 0) ^ w239167.natDegree)
    (by rw [map_sub, w618899.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ w239167.natDegree - q₀).map (mapRingHom (algebraMap F k)) = w239167 := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have w795580 : (X ^ w239167.natDegree - q₀).natDegree = w239167.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have w639332 : ∀ j i, algebraMap F k (((X ^ w239167.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans w654377.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ w239167.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ w072924, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, w639332]
    exact ((G.coeff j).coeff i).2
  · rw [w639332, w203673, ← w075897]
    simp only [coeff_map, coe_mapRingHom]
  · rw [w795580]
    exact w511102
  · rw [w381020, hx, hy, ← w813183 (B := k), ← derivative_map, hG₀, ← w654377,
      derivative_map, w813183]
    exact w573381

end v760493

end w439130.w250134
