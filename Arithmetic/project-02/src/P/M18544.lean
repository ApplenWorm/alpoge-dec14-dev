import P.M35447

noncomputable section

namespace w439130.w902588.w647378

namespace w846066

open MvPolynomial

def w936590 {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ v746011 a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem w301776 {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    w284285 a b c = w936590 a b c := rfl

theorem w911152 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (w936590 a b c) = w936590 a b (fun p => φ (c p)) := by
  simp [w936590, map_sum]

theorem w120540 {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ v746011 a b, c p = c' p) : w936590 a b c = w936590 a b c' := by
  unfold w936590
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem w450186 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def w090936 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem w443208 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (w090936 P o) = w090936 (map φ P) o := by
  cases o <;> simp [w090936, pderiv_map]

theorem w320230 {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    w457638 f p ↔ ∀ o, eval p (w090936 f o) = 0 := by
  simp [w457638, Option.forall, w090936]


theorem w174151 (hPG : w878431) {k F : Type} [Field k] [Field F] [Algebra k F]
    [w030724 k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : w877358 k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : w486150 F a b c x y P) :
    {p : Fin 2 → k | w457638 (w284285 a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem w201404 (hSub : w351413) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | w457638 f p}.Finite) {p : Fin 2 → Ω} (hp : w457638 f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (w320230 _ _).2 fun o => ?_
    have h1 := w450186 (σ : Ω →+* Ω) s (w090936 f o)
    rw [(w320230 _ _).1 hs o, map_zero, w443208, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have w981990 : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (w981990 σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have w307765 : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => w307765 (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem w201077 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have w569935 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, w569935 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, w190203, w793474⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 w190203, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact w793474
  exact hA.restrictScalars (R := E)

abbrev w937576 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(v746011 a b) ⊕ (↥Z × Fin 2)

abbrev v834990 (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def w812800 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (w937576 a b Z) ℂ :=
  if h : p ∈ v746011 a b then X (Sum.inl ⟨p, h⟩) else 0

def w399135 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : v834990 Z) : MvPolynomial (w937576 a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (w090936 (w936590 a b (w812800 a b Z)) l.2)

def w985147 (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : w937576 a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun w174531 => w174531.1.1 w174531.2)

theorem w168280 {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (w937576 a b Z) ℂ →+* S) (l : v834990 Z) :
    φ (w399135 a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (w090936 (w936590 a b fun p => φ (w812800 a b Z p)) l.2) := by
  rw [w399135, w450186, w443208, w911152]

theorem w087025 {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ v746011 a b := by
  simp [v746011]
  omega

end w846066

open w846066 MvPolynomial in
theorem w458487 : w107013 := by
  classical
  intro w851784 w942394 w647901 hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, w512847, w088007⟩ := w851784 a b ha hb hab
  obtain ⟨Z', w552206, w945825⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (w985147 a b c₀ Z') (w399135 a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (w320230 _ _).1 (w088007 z (w552206 z.2)) o
    rw [w168280, w120540 a b (c' := c₀) fun p hp => by
      simp [w812800, hp, w985147]]
    simp only [eval_X, w985147, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, w592256, w130203⟩ :=
    w942394 (w937576 a b Z') (v834990 Z') (w399135 a b Z') (w985147 a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ v746011 a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (w812800 a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ v746011 a b <;> simp [w812800, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have w523213 : ∀ z, w457638 (w284285 a b c) (q z) := by
    intro z
    refine (w320230 _ _).2 fun o => ?_
    have h1 := w168280 (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [w985147, sub_eq_zero] using h1
  have w076920 : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), w087025 ha⟩)) (by simpa [c, w087025 ha] using h0)
    exact hc₀ (by simpa [w985147] using h1)
  obtain ⟨F, _, _, _, w943003, w616670, P, hP⟩ := w647901 Ω a b c ha hb hab w076920
  have w675291 := hPG Ω F a b c w943003 w616670 P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact w523213 z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at w675291
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at w130203
  set E := IntermediateField.adjoin ℂ (c '' v746011 a b)
  have w613851 : ∀ p ∈ v746011 a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := w174151 hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, w613851 j.1 j.2⟩ : E)
    · refine w201404 hSub E (w284285 a b c) (fun σ hσ => ?_) hfin (w523213 z) i
      rw [w301776, w911152]
      exact w120540 a b fun p hp => hσ _ (w613851 p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, w943003, w616670,
    P, s, hP, ?_, w592256, ?_, w201077 E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end w439130.w902588.w647378
