import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open CategoryTheory AlgebraicGeometry Module

theorem w673030 {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : w077896 b m s z) (hb : b ⊆ b') : w077896 b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem w197407 {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : w147810 τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : w147810 τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem w901021 {Φ : w919280} {E : Type} [Field E] (φ : Φ.w233111 E)
    (w : φ.C.X) : Φ.π (φ.i w) = v586620 φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem w881353 {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ w338772 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem w050224 : w415101 := by
  classical
  intro _ hU hV w347809 hR w161318 w862524 hA w875129 w319278 w528673 w903072 w378257 Φ ν ν' s r k n hgen hfm hpres
  have w812574 : w538774 Φ.c := fun y => (w862524 Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, w784698 z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ w461946 z :=
    w528673 Φ.X ν ν' Φ.c s r k w812574 hpres
  choose O j w598112 hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, w713667, w603770⟩ := w319278 Φ.X Φ.T Φ.π Φ.c O w812574 hgen w598112
  choose w214008 hWV w440107 w818525 w438047 using w603770
  choose y hy using w214008
  obtain ⟨w716020, P, w730649⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin w716020), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).w918602).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).w918602,
        w818004 ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨w616946, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := w818525 i w hwV
        have hu := (P l).unit w w616946
        have hc := (w862524 Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w w616946).1
  obtain ⟨N₀, hN₀⟩ := w347809 Φ (Fin ν₁) (Fin w716020) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).w918602) w713667 w730649
    (fun i => ⟨hWV i, w440107 i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (w438047 i w hw)⟩) hS'
  have hpat := fun l => w378257 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b w829438 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, w365541, w114966⟩ := w875129 Φ E φ x
  obtain ⟨l₁, hl₁, w759487⟩ := w903072 Φ.X ν ν' Φ.c s r k w812574 hpres E (x.1 ≫ φ.i) a b m ha hb
  have w512847 := fun l => hpat l E φ τ κ z G w365541 w829438
  choose w447730 w659849 w819091 w242358 using w512847
  have w167635 : ∀ w : φ.C.X, Φ.π (φ.i w) = v586620 φ.t := w901021 φ
  have hq : v586620 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : v586620 (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have w021286 : ∀ i, v586620 (x.1 ≫ φ.i) ∈ W i → v586620 φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (v586620 (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, w167635] at h1
  obtain ⟨⟨w986298, w000421, w906118⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨w023991, w216979, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have w107972 : ∀ i, v586620 (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      v230335 φ.q (η i / Φ.c (v586620 φ.q) ^ m) η' ∧
      v230335 (x.1 ≫ φ.i) (η i / Φ.c (v586620 (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := w438047 i _ hi
    have hreg : η i / Φ.c (v586620 φ.q) ^ m ∈ w461946 (v586620 φ.q) := by
      rw [hq]
      exact w818525 i _ (by rw [w167635]; exact w021286 i hi)
    exact ⟨w023991 ⟨_, hreg⟩, w986298 ⟨_, hu.2.1⟩, (w216979 _ _).2 ⟨hreg, rfl⟩, (w000421 _ _).2 ⟨hu.2.1, rfl⟩,
      (w906118 _).2 hu⟩
  choose η' α w018422 hα hα0 using w107972
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // v586620 (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion w447730, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact w114966 ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => w818525 i _ (by rw [w167635]; exact w021286 i hi)) (w018422 i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => w659849 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ w338772 G + (finrank ℚ E : ℝ) := by
      have := w881353 G
      positivity
    refine w197407 (w819091 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, w773264⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', w604807, w533777⟩ := w773264 _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ w604807, ?_⟩
      have w458178 : η i ≠ 0 := fun h => (w438047 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := w759487 (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) w533777 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (w470903 _), (w161318 E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, w700477⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, w395399, w604799⟩ := w242358 l β' (η i) (η' i hi) hβ' w700477 (w018422 i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, w395399⟩,
        w673030 w604799 ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end w439130.w285463.v861911
