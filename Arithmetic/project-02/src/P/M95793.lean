import P.M65237

noncomputable section
namespace w439130.w285463.v296206.v287062
open CategoryTheory Limits AlgebraicGeometry Polynomial IntermediateField v861911 TopologicalSpace

theorem w520549 {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W : ValuationSubring K}
    (hu : F⟮u⟯ = ⊤) (o : Over F W) (S : Set (ValuationSubring K)) (hS : S.Finite) :
    (∀ V ∈ S, Over F V ∧ ¬ W ≤ V) → ∃ m > 0, ∃ g : K, (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧
      W.valuation g = max 1 (W.valuation u) ^ m ∧ ∀ V ∈ S, V.valuation g < max 1 (V.valuation u) ^ m := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _
    rcases le_total (W.valuation u) 1 with h | h
    · exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [max_eq_left h], by simp⟩
    · exact ⟨1, one_pos, u, fun V _ => by simp, by simp [max_eq_right h], by simp⟩
  | @insert V₀ S _ _ ih =>
    intro H
    obtain ⟨m, hm, g, h1, h2, h3⟩ := ih fun V hV => H V (.inr hV)
    obtain ⟨m', -, g', w456038, w475049, w303567⟩ := v305510 hu o (H V₀ (.inl rfl)).1 (H V₀ (.inl rfl)).2
    have pos : ∀ (V : ValuationSubring K) n, 0 < max 1 (V.valuation u) ^ n := fun V n =>
      pow_pos (lt_max_of_lt_left one_pos) n
    refine ⟨m + m', by omega, g * g', fun V v => ?_, ?_, fun V hV => ?_⟩ <;> rw [map_mul, pow_add]
    · exact mul_le_mul' (h1 V v) (w456038 V v)
    · rw [h2, w475049]
    · have v := (H V hV).1
      rcases hV with rfl | hV
      · exact (mul_le_mul' (h1 V v) le_rfl).trans_lt (mul_lt_mul_of_pos_left ((w456038 V v).lt_of_ne w303567) (pos _ _))
      · exact (mul_le_mul' le_rfl (w456038 V v)).trans_lt (mul_lt_mul_of_pos_right (h3 V hV) (pos _ _))

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem w127389 (h : v230335 p f a) (h' : v230335 p g b) : v230335 p (f + g) (a + b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s + t, map_add _ _ _, map_add _ _ _⟩

theorem w289981 (h : v230335 p f a) (h' : v230335 p g b) : v230335 p (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem w958109 : v230335 p 1 1 := ⟨1, map_one _, map_one _⟩

theorem w334733 (h : v230335 p f a) (h' : v230335 p f b) : a = b := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, e, rfl⟩ := h'
  rw [IsFractionRing.injective _ _ e]

theorem w070338 (h : v230335 p f a) : f ∈ w461946 (v586620 p) := h.imp fun _ e => e.1

theorem w092835 (h : f ∈ w461946 (v586620 p)) : ∃ a, v230335 p f a := h.elim fun s e => ⟨_, s, e, rfl⟩

theorem w139333 (v : w189488) (h : v230335 p f a) : a ≠ 0 ↔ w784698 (v586620 p) f := by
  obtain ⟨φ, h1, h2⟩ := (v X L p).1
  obtain ⟨e, rfl⟩ := (h1 f a).1 h
  exact h2 _

theorem w548287 {U : X.Opens} {y : X} (h : y ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes y).mem_open U.2 h

theorem v849161 (v : w189488) (s : w795906) {p' : Spec (.of L) ⟶ X} (e : v586620 p = v586620 p')
    (h : ∀ f z, v230335 p f z → v230335 p' f z) : p = p' := by
  obtain ⟨V, hV, m, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (v586620 p))
  obtain ⟨φ, hφ⟩ := ((s X V L).1 p).1 m
  have k : ∀ g, w868817 p g (φ g) := fun g => ((hφ g).1 _).2 rfl
  exact ((s X V L).2 hV φ).unique k fun g => ((v X L p').2.1 V (w548287 m) g _ (e ▸ m)).1
    (h _ _ (((v X L p).2.1 V (w548287 m) g _ m).2 (k g)))

end

variable {F : Type} [Field F] {C : w285463 F}

structure w062003 (W : C.X → ValuationSubring C.field) : Prop where
  mem : ∀ x f, f ∈ w461946 x ↔ f ∈ W x
  base : ∀ x, Over F (W x)
  inj : Function.Injective W
  w069986 : ∀ V, Over F V → ∃ x, W x = V
  closed : ∀ x, x ≠ genericPoint C.X → IsClosed {x} ∧ ∀ y, W y ≤ W x → y = x
  const : ∀ f, (∀ V : ValuationSubring C.field, Over F V → f ∈ V) ↔ ∃ c, algebraMap F C.field c = f
  centre : ∀ x y : C.v294081, x.v903378 = y.v903378 → x = y
  point : ∀ V ∈ w683356 F C.field, ∃ x : C.v294081, W x.v903378 = V

theorem v101491 [PerfectField F] (b : w037467) (C : w285463 F) : ∃ W, w062003 (C := C) W := by
  obtain ⟨h, e, he⟩ := b.w878208 F C
  obtain ⟨-, p, -, q⟩ := b.w885677 F C.field h
  obtain ⟨r, hr⟩ := b.w957780 F C
  have inj : Function.Injective fun x => (e x).1 := fun x y h => e.injective (Subtype.ext h)
  have top : (e (genericPoint C.X)).1 = ⊤ := by_contra fun h => ((he _).2 h).2 rfl
  refine ⟨fun x => (e x).1, fun x f => by rw [← (he x).1]; rfl, fun x => (e x).2, inj,
    fun V v => ⟨e.symm ⟨V, v⟩, by simp⟩, fun x hx => ?_, fun f => ⟨fun h => b.w088202 F C f ((p f).1 h), ?_⟩,
    fun x y h => r.injective (Subtype.ext (ValuationSubring.toSubring_injective (by rw [hr, hr, h]))),
    fun V v => ⟨r.symm ⟨V, v⟩, ValuationSubring.toSubring_injective (by rw [(he _).1, ← hr]; simp)⟩⟩
  · have n : (e x).1 ≠ ⊤ := fun h => hx (inj (h.trans top.symm))
    refine ⟨((he x).2 n).1, fun y hy => inj ?_⟩
    have n' : (e y).1 ≠ ⊤ := fun h => n (top_le_iff.1 (h ▸ hy))
    exact (hy.eq_or_lt).resolve_right fun h => n (((q _ (e y).2).1 n').2.2 _ h)
  · rintro ⟨c, rfl⟩ V v
    exact v c

variable {W : C.X → ValuationSubring C.field} (w : w062003 W) {u : C.field}
include w

theorem w062003.v791575 (x f) : w784698 x f ↔ (W x).valuation f = 1 := by rw [w083515, w784698, w.mem, w.mem]

theorem w062003.v269580 {x f} (h : f ∈ w461946 x) : (W x).valuation f < 1 ↔ ¬ w784698 x f := by
  rw [w.v791575, lt_iff_le_and_ne, and_iff_right (((W x).valuation_le_one_iff _).2 ((w.mem _ _).1 h))]

theorem w062003.v665726 (v : w189488) {L : Type} [Field L] {p : Spec (.of L) ⟶ C.X} {f}
    (h : (W (v586620 p)).valuation f < 1) : v230335 p f 0 := by
  obtain ⟨a, ha⟩ := w092835 ((w.mem _ _).2 (w602033 h))
  rwa [not_not.1 (mt (w139333 v ha).1 ((w.v269580 (w070338 ha)).1 h))] at ha

theorem w062003.v327114 {O : C.X.Opens} {y} (h : y ∈ O) : ((O : Set C.X)ᶜ).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : IsNoetherian C.X := {}
  obtain ⟨S, h1, h2, h3, e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible O.2.isClosed_compl
  have e' : (O : Set C.X)ᶜ = ⋃₀ S := e
  refine e' ▸ h1.sUnion fun t ht => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (h3 t ht) (h2 t ht)
  have n : x ≠ genericPoint C.X := by
    rintro rfl
    exact (e'.ge ⟨t, ht, hx.mem⟩) (w548287 h)
  rw [← hx.def, (w.closed x n).1.closure_eq]
  exact Set.finite_singleton x

theorem w062003.w649625 (hu : F⟮u⟯ = ⊤) {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) : w440953 C.hom c := by
  intro O y hy
  obtain ⟨m, hm, g, h1, h2, h3⟩ := w520549 hu (w.base y) _ ((w.v327114 hy).image W) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨w.base z, fun h => hz ((w.closed z (by rintro rfl; exact hz (w548287 hy))).2 y h ▸ hy)⟩)
  have pos : ∀ z, 0 < max 1 ((W z).valuation u) ^ m := fun z => pow_pos (lt_max_of_lt_left one_pos) m
  have e : ∀ z, (W z).valuation (η ^ m * g / c z ^ m) = (W z).valuation g / max 1 ((W z).valuation u) ^ m := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hc, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (by simpa using h0))]
  refine ⟨m, hm, ⊤, η ^ m * g, trivial, by rw [w.v791575, e, h2, div_self (pos y).ne'], fun z _ => ⟨?_, fun h => ?_⟩⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff, e]
    exact div_le_one_of_le₀ (h1 _ (w.base z)) zero_le
  · rw [w.v791575, e, div_eq_one_iff_eq (pos z).ne'] at h
    exact by_contra fun n => (h3 _ ⟨z, n, rfl⟩).ne h

omit w in
theorem w414660 (x : C.v294081) : IsClosedImmersion x.1 ∧ IsClosed {x.v903378} := by
  have : IsClosedImmersion (x.1 ≫ C.hom) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp _ C.hom
  exact ⟨this, (Set.image_singleton (f := x.1)).subst
    (x.1.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := IsLocalRing.closedPoint F)))⟩

theorem w062003.v589447 {n : ℕ} (y : Fin n → C.v294081) (hy : Function.Injective y) : ∃ (Z : Scheme.{0}) (z : Z ⟶ C.X),
    IsClosedImmersion z ∧ Etale (z ≫ C.hom) ∧ IsReduced Z ∧ Set.range z = Set.range fun j => (y j).v903378 := by
  let g : Fin n → Scheme.{0} := fun _ => Spec (.of F)
  let z : ∐ g ⟶ C.X := Sigma.desc fun j => (y j).1
  have cl := fun j => (w414660 (y j)).1
  have w156992 : ∀ j, z (Sigma.ι g j (IsLocalRing.closedPoint F)) = (y j).v903378 := fun j =>
    congrArg (fun q : Spec (.of F) ⟶ C.X => q (IsLocalRing.closedPoint F)) (Sigma.ι_comp_desc (fun j => (y j).1) j)
  have all : ∀ s, ∃ j, s = Sigma.ι g j (IsLocalRing.closedPoint F) := fun s => by
    obtain ⟨j, x, rfl⟩ := (sigmaOpenCover g).exists_eq s
    exact ⟨j, congrArg (Sigma.ι g j) (Subsingleton.elim (α := PrimeSpectrum F) _ _)⟩
  have hs : SurjectiveOnStalks z := IsZariskiLocalAtSource.sigmaDesc fun j => inferInstance
  refine ⟨_, z, ⟨.of_continuous_injective_isClosedMap z.continuous (fun s t h => ?_) fun T _ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := all s
    obtain ⟨k, rfl⟩ := all t
    rw [w156992, w156992] at h
    rw [hy (w.centre _ _ h)]
  · have : z '' T = ⋃ j ∈ {j | Sigma.ι g j (IsLocalRing.closedPoint F) ∈ T}, {(y j).v903378} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      refine ⟨?_, fun ⟨j, h, e⟩ => ⟨_, h, (w156992 j).trans e.symm⟩⟩
      rintro ⟨s, h, rfl⟩
      obtain ⟨j, rfl⟩ := all s
      exact ⟨j, h, w156992 j⟩
    exact this ▸ (Set.toFinite _).isClosed_biUnion fun j _ => (w414660 (y j)).2
  · have : z ≫ C.hom = Limits.Sigma.desc (f := g) fun _ => 𝟙 (Spec (.of F)) := Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, (y j).2]
    have _ : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun j => inferInstanceAs (Etale (𝟙 (Spec (.of F))))
  · exact @IsReduced.of_openCover _ (sigmaOpenCover g) fun _ => inferInstanceAs (IsReduced (Spec (.of F)))
  · refine Set.ext fun x => ⟨?_, fun ⟨j, e⟩ => ⟨_, (w156992 j).trans e⟩⟩
    rintro ⟨s, rfl⟩
    obtain ⟨j, rfl⟩ := all s
    exact ⟨j, (w156992 j).symm⟩

omit w in
theorem w399135 (l : w246068) (s : v768034) {Z : Scheme.{0}} [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (f : C.field) (w085608 : f ≠ 0) (O : C.X.Opens) (y) (hy : y ∈ O) (h : ∀ x ∈ O, f ∈ w461946 x ∧
      (x ∈ Set.range z → ¬ w784698 x f) ∧ ∀ b ∈ w461946 x, (x ∈ Set.range z → ¬ w784698 x b) → b / f ∈ w461946 x) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧ U.1 ≤ O ∧
      z.ker.ideal U = Ideal.span {a} ∧ C.X.presheaf.germ U.1 _ h a = f := by
  obtain ⟨U, hU, m, le⟩ := exists_isAffineOpen_mem_and_subset hy
  have g := w548287 m
  have S := (s F C.X C.hom U g).2.1
  obtain ⟨_, a, ha⟩ := (S f).2 fun x hx => (h x (le hx)).1
  have K : ∀ b : Γ(C.X, U), b ∈ z.ker.ideal ⟨U, hU⟩ ↔
      ∀ x ∈ U, x ∈ Set.range z → ¬ w784698 x (C.X.presheaf.germ U _ g b) := fun b => by
    rw [z.ker_apply, RingHom.mem_ker]
    refine (basicOpen_eq_bot_iff _).symm.trans ?_
    rw [← Scheme.preimage_basicOpen, eq_bot_iff]
    refine ⟨?_, fun H t ht => H _ (C.X.basicOpen_le b ht) ⟨t, rfl⟩
      (((l C.X).2.2 U g b _ (C.X.basicOpen_le b ht)).2.2 ht)⟩
    rintro H _ hx ⟨t, rfl⟩ e
    exact H (((l C.X).2.2 U g b _ hx).2.1 e)
  refine ⟨⟨U, hU⟩, g, a, m, le, le_antisymm (fun b hb => ?_) ?_, ha⟩
  · obtain ⟨_, c, hc⟩ := (S (C.X.presheaf.germ U _ g b / f)).2 fun x hx =>
      (h x (le hx)).2.2 _ ((l C.X).2.2 U g b x hx).1 ((K b).1 hb x hx)
    refine Ideal.mem_span_singleton'.2 ⟨c, germ_injective_of_isIntegral C.X _ g ?_⟩
    rw [map_mul, hc, ha]
    exact div_mul_cancel₀ (G₀ := C.field) _ w085608
  · rw [Ideal.span_singleton_le_iff_mem, K, ha]
    exact fun x hx => (h x (le hx)).2.1

section
variable (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : w189488) {L : Type} [Field L]
  {p : Spec (.of L) ⟶ C.X} {a : L}
include hF v

theorem w062003.v185148 (h : v230335 p u a) (σ : F →+* L) (q : F[X]) : v230335 p (aeval u q) (q.eval₂ σ a) := by
  obtain ⟨φ, h1, -⟩ := (v C.X L p).1
  have c : ∀ x, v230335 p (algebraMap F C.field x) (σ x) := fun x => (h1 _ _).2 ⟨(w.mem _ _).2 (w.base _ x),
    DFunLike.congr_fun ((hF L).elim (φ.comp ((algebraMap F C.field).codRestrict _
      fun x => (w.mem _ _).2 (w.base _ x))) σ) x⟩
  induction q using Polynomial.induction_on with
  | C x => simpa using c x
  | add p q hp hq => simpa [eval₂_add] using w127389 hp hq
  | monomial n x H => simpa [pow_succ, mul_assoc] using w289981 H h

theorem w062003.v687809 (hu : F⟮u⟯ = ⊤) (h : v230335 p u a) (σ : F →+* L) {f z} (hf : v230335 p f z) : ∃ r q : F[X],
    q.eval₂ σ a ≠ 0 ∧ f * aeval u q = aeval u r ∧ z * q.eval₂ σ a = r.eval₂ σ a := by
  obtain ⟨r, q, hq, e⟩ := w348245 hu (w.base _) ((w.mem _ _).1 (w070338 h)) ((w.mem _ _).1 (w070338 hf))
  rw [eq_div_iff (w083515.1 hq).1] at e
  exact ⟨r, q, (w139333 v (w.v185148 hF v h σ q)).2 ((w.v791575 _ _).2 hq), e,
    w334733 (e ▸ w289981 hf (w.v185148 hF v h σ q)) (w.v185148 hF v h σ r)⟩

theorem w062003.ext (s : w795906) (hu : F⟮u⟯ = ⊤) {p' : Spec (.of L) ⟶ C.X} (h : v230335 p u a) (h' : v230335 p' u a) :
    p = p' := by
  let σ : F →+* L := (Spec.preimage (p ≫ C.hom)).hom
  have le : ∀ {p p' : Spec (.of L) ⟶ C.X}, v230335 p u a → v230335 p' u a → W (v586620 p) ≤ W (v586620 p') := fun h h' =>
    w741303 hu (w.base _) (w.base _) ((w.mem _ _).1 (w070338 h)) ((w.mem _ _).1 (w070338 h')) fun q e =>
      (w.v791575 _ _).1 ((w139333 v (w.v185148 hF v h' σ q)).1 ((w139333 v (w.v185148 hF v h σ q)).2 ((w.v791575 _ _).2 e)))
  have e := w.inj (le_antisymm (le h h') (le h' h))
  refine v849161 v s e fun f z hf => ?_
  obtain ⟨z', hz⟩ := w092835 (p := p') (e ▸ w070338 hf)
  obtain ⟨r, q, n, e1, e2⟩ := w.v687809 hF v hu h σ hf
  have w694113 := w334733 (e1 ▸ w289981 hz (w.v185148 hF v h' σ q)) (w.v185148 hF v h' σ r)
  rwa [mul_right_cancel₀ n (e2.trans w694113.symm)]

end

end w439130.w285463.v296206.v287062
