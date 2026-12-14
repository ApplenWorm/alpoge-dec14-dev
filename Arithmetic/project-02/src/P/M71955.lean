import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 v084879
open scoped NNReal Classical Matrix

namespace w747720

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def w688499 (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem w635767 (f : F) : w688499 σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (w972342 V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem w173055 (a b : (V.comap (σ : F →+* F)).ValueGroup) : w688499 σ V a ≤ w688499 σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [w635767, w635767]
  exact (w848921 V (σ : F →+* F) f g).symm

theorem w339931 : Monotone (w688499 σ V) := fun _ _ h => (w173055 σ V _ _).2 h

theorem w166842 {a b : (V.comap (σ : F →+* F)).ValueGroup} : w688499 σ V a = w688499 σ V b ↔ a = b := by
  simp only [le_antisymm_iff, w173055]

theorem w232609 (a b : (V.comap (σ : F →+* F)).ValueGroup) : w688499 σ V (a * b) = w688499 σ V a * w688499 σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, w635767, w635767, w635767, map_mul, map_mul]

theorem w534469 : w688499 σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, w635767, map_zero, map_zero]

theorem w795663 : w688499 σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, w635767, map_one, map_one]

theorem w320887 (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : w688499 σ V (a ^ n) = w688499 σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w795663]
  | succ n ih => rw [pow_succ, w232609, ih, pow_succ]

theorem w964852 (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    w688499 σ V (max a b) = max (w688499 σ V a) (w688499 σ V b) :=
  (w339931 σ V).map_max

theorem w635392 {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    w688499 σ V (s.sup g) = s.sup fun i => w688499 σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (w964852 σ V) (by simp only [bot_eq_zero, w534469])

end Value

section Span

theorem w190778 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem w214367 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact w190778 f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact w190778 f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : w205338 Ω F F)

def w042267 (ρ : ℕ) : w467740 F ρ →+ w467740 F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def w327781 : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def w603349 (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def w152560 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem w324201 {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : w467740 F ρ) :
    w042267 j ρ (c • g) = w152560 j V c • w042267 j ρ g := by
  ext i <;> simp [w042267, w152560, Algebra.smul_def]

theorem w485915 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    w327781 j (c • g) = w152560 j V c • w327781 j g := by
  ext <;> simp [w327781, w152560, Algebra.smul_def]

def w484473 (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem w440125 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : w603349 τ ρ (c • v) = w484473 τ h c • w603349 τ ρ v := by
  ext i; simp [w603349, w484473, Subring.smul_def]

theorem w490059 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := w190778 (w484473 τ.symm h') (w603349 τ.symm ρ) (w440125 τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [w603349, Set.image_image, e] using this
  · intro hw
    exact w190778 (w484473 τ h) (w603349 τ ρ) (w440125 τ h) A ⟨w, hw, rfl⟩

end Maps

section w531080

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : w205338 Ω F F}

theorem w800028 (d : Finset (w702225 Ω F ρ)) :
    (w410163 (d.image (w702225.v481252 j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (w410163 d : Set (Fin ρ → Ω)) := by
  simp only [w410163, Finset.coe_image, Set.image_image]; rfl

theorem w847048 (d : Finset (w702225 Ω F ρ)) :
    (w648733 (d.image (w702225.v481252 j)) : Set (w467740 F ρ)) = w042267 j ρ '' (w648733 d : Set (w467740 F ρ)) := by
  simp only [w648733, Finset.coe_image, Set.image_image]; rfl

theorem w161169 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (w702225 Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ v142819 b (d.image (w702225.v481252 j)) ↔ v ∈ v142819 b' d := by
  have e : ∀ i : w702225 Ω F ρ, (w702225.v481252 j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [w702225.v481252]
  simp only [v142819, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, w800028, w490059 j.τ h]

theorem v276773 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (w702225 Ω F ρ)) :
    v142819 b (d.image (w702225.v481252 j)) = (j.τ ∘ ·) '' v142819 b' d := by
  ext v
  constructor
  · intro w573381
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (w161169 h d _).1 (by rw [e]; exact w573381), e⟩
  · rintro ⟨v, w573381, rfl⟩
    exact (w161169 h d v).2 w573381

theorem w909446 (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem w107852 (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (w943557 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, w943557]

variable (j) in
theorem w896970 (V : ValuationSubring F) (d : Finset (w702225 Ω F ρ)) :
    w592866 (d.image (w702225.v481252 j)) V = w688499 j.σ V (w592866 d (V.comap (j.σ : F →+* F))) := by
  rw [w592866, w592866, w635392, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (w635767 _ _ _).symm

variable (j) in
theorem w768982 (V : ValuationSubring F) (d : Finset (w702225 Ω F ρ)) :
    v458770 (d.image (w702225.v481252 j)) V = w688499 j.σ V (v458770 d (V.comap (j.σ : F →+* F))) := by
  rw [v458770, v458770, w635392, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (w635767 _ _ _).symm

theorem w284523 (hj : E.v414455 L t j) (V : ValuationSubring F) :
    w731930 t E V = w688499 j.σ V (w731930 t E (V.comap (j.σ : F →+* F))) := by
  rw [w731930, w731930, w320887, w964852, w795663, w635767, j.comm, hj.base]

theorem w396250 (hj : E.v414455 L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = w688499 j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [w635392]
  exact Finset.sup_congr rfl fun q hq => by rw [w635767, hj.l q hq]

theorem w992191 (hj : E.v414455 L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.v674267 V i = j.σ (E.v674267 (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.v674267, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem w953407 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : w165908 b V) : w165908 b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end w531080

section w618230

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : w205338 Ω F F}

theorem w207285 {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : w042267 j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [w042267, up, j.comm]

theorem w174028 (hj : E.v414455 L t j) {n : ℕ} {d : Finset (w702225 Ω F ρ)} (h : w668408 E n d) :
    w668408 E n (d.image (w702225.v481252 j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [w702225.v481252] using hc⟩
  · rw [w800028, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), w603349 j.τ ρ (c • m) = j.τ c • w603349 j.τ ρ m := fun c m => by
      ext; simp [w603349]
    have e : w603349 j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [w603349]
    exact w190778 (fun c : Ω => j.τ c) (w603349 j.τ ρ) hT (w410163 d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [w896970, w396250 hj, ← w320887, ← w320887, h1]
    · rw [w768982, w396250 hj, ← w320887, ← w320887, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (w173055 j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [w635767, ← w896970] at this
      simpa [w702225.v481252, w992191 hj V k, map_sub, map_mul] using this

theorem w713080 (hj : E.v414455 L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (w702225 Ω F ρ)} {V : ValuationSubring F} (hF : w514595 t E b' d (V.comap (j.σ : F →+* F))) :
    w514595 t E b (d.image (w702225.v481252 j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, w217862⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (w161169 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [w800028]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← w635767, hvu, w896970]
  · rw [w847048, w214367 (w152560 j V) (w042267 j ρ) (w324201 j V) w217862, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, v276773 h d, Set.image_image]
    simp only [w207285, map_div₀]
    rfl
  · have := congrArg (w688499 j.σ V) heq
    rw [w232609, w232609, w320887, w320887, w635767, w635767, ← w284523 hj, ← w396250 hj, map_mul] at this
    exact this

theorem w341852 (hj : E.v414455 L t j) (g : w467740 F ρ) : w687699 E.κ (w042267 j ρ g) = w327781 j (w687699 E.κ g) := by
  ext <;> simp [w687699, w042267, w327781, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem w756164 (hj : E.v414455 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    w327781 j (s • v231836 E.a E.X.D f) = j.σ s • v231836 E.a E.X.D (j.σ f) := by
  ext <;> simp [w327781, v231836, hj.a, hD, map_div₀]

theorem w536447 (hj : E.v414455 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (w702225 Ω F ρ)}
    {V : ValuationSubring F} (hL : w411677 E d (V.comap (j.σ : F →+* F))) : w411677 E (d.image (w702225.v481252 j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := w190778 (w152560 j V) (w327781 j) (w485915 j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (w702225.v481252 j i₀).g = w042267 j ρ i₀.g := rfl
  rw [e, w341852 hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', w756164 hj hD _ _⟩

theorem w124221 (hj : E.v414455 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : w267866 L t}
    (hm : b.w492574 j.τ b') {n : ℕ} {d : Finset (w702225 Ω F ρ)} (hF : w042895 L t E n b'.1 d) :
    w042895 L t E n b.1 (d.image (w702225.v481252 j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨w174028 hj hF.adm, fun V hV => w713080 hj h (hF.w253013 _ (w953407 h hV)),
    fun V hV => w536447 hj hD (hF.log _ (w953407 h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.w422886
  refine ⟨c, ?_⟩
  rw [v276773 h]
  rintro _ ⟨v, w573381, rfl⟩
  have := hc v w573381
  rw [h, map_mul, map_sub, hj.base, hj.const, ← w909446 j.τ _ _ hj.κ] at this
  exact this

theorem w995625 (hj : E.v414455 L t j) {b b' : w267866 L t} (hm : b.w492574 j.τ b') {d : Finset (w702225 Ω F ρ)}
    {z y : ℝ} (hP : w711897 E b'.1 d z y) : w711897 E b.1 (d.image (w702225.v481252 j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have w557112 : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(w161169 h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [v276773 h]
    rintro _ ⟨v, w573381, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, w490059 j.τ h]
    exact h1 v w573381
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, w107852 j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [w557112]
    exact (map_ne_zero _).2 h3
  · rw [w557112, w557112, ← h, ← h]
    exact h4

end w618230

end w747720

open w747720 in
theorem w333863 : w506305 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.w221004 Ω F E.X j hj.x).1
  exact ⟨w124221 hj hD hm, fun z y hP => w995625 hj hm hP⟩

end w439130.w893729.v024315
