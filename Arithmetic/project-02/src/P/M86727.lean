import P.M42263

noncomputable section

namespace w439130.w285463



namespace w415987
open w705092 CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem v544131 (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem w140173 {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem w177648 {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact w140173 hw (hneg _ (not_le.1 hlt))

theorem v593939 {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have w472461 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [w472461]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [w472461]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem w181437 {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have w472461 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact w140173 (mul_ne_zero hg0 hw) (by rw [w472461]; exact hneg _ (not_le.1 hlt))

theorem w359469 {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := w140173 w029106
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [v544131, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have w579870 : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [v544131]
    simp
  have hu0 : (derivative F f).order = 0 := w177648 hneg (by rw [w579870]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← w579870, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (v593939 hu0 hu hk).2, ih, w579870, pow_succ]

end Series

section w262670
variable {F : Type} [Field F]

theorem w901203 (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem w830498 (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem w771712 {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem w179618 {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v w573381 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn w573381
    apply w573381
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v w573381 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn w573381
    apply w573381
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem w900144 {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := w771712 hc
  simp only [w901203 _ (ha _) hc, w830498 _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v w573381 => ?_
    simp only [Function.mem_support] at w573381
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at w573381
    exact w573381 rfl
  have w344415 : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v w573381 => ?_
    simp only [Function.mem_support] at w573381
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at w573381
    exact w573381 rfl
  rw [finsum_add_distrib hs1 w344415, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end w262670

section w569116
variable {F : Type} [Field F] {C : w285463 F}

theorem w167830 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = w461946 x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.w112251 (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ w108540 F m (W : Set C.field) := by
  intro ω
  have w181343 : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((w461946 x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [w112251, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← w181343, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [w181343] at this

theorem w416687 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = w461946 x) (x : C.X) {g : C.field}
    (h : w593040 x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end w569116

theorem v044035 (G : w486896) (w432594 : w374779) (w126389 : w365752) (w147088 : w679601)
    (w572634 : w206388) (w361493 : w654802) : w405962 := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have w653367 : w199692 F C.field := (G.words' F C).1
  obtain ⟨-, e, w681963⟩ := G.w878208 F C
  have he : ∀ x, (e x).1.toSubring = w461946 x := fun x => (w681963 x).1
  have hPx := w361493 F C x j hx
  have w592256 : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := w653367.2 t halg
    rw [AlgHom.commutes] at ht
    apply (w359469 ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).v903378).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : w801563 j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).v903378).2, fun f c hf => w416687 e he _ (hχ i f c hf)⟩
  have w618899 := w167830 e he (fun i => (y i).v903378) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := w359469 (F := F) ht m
    have w654578 := w592256 t ht
    have w117491 := w572634 F C.field w653367 j t m ⟨t, ht⟩ w654578 hm n χ P hPc
    have w744763 := w126389 F C.field w653367 j t m ⟨t, ht⟩ w654578 hm
    have w973422 := w147088 F C.field w653367 j t m ⟨t, ht⟩ w654578 hm
    choose s hs1 w344415 using fun v => (w117491 (η v)).1 (hη v).1
    choose s' w497691 w088121 using fun v => (w117491 (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := w181437 hw0 hw h1 h2
      have h3 := (v593939 hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have w018422 := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have w425588 := fun v => key (s' v) (θ v) (w497691 v) (hθ v).1.1 (hθ v).2.1
    have w539228 : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (w179618 hc m _).1 ?_
      simpa only [(w425588 _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(w618899 _).2 (w344415 v), (hPx.2 _ _).2 ⟨(w018422 v).1, rfl⟩, (w018422 v).2.2⟩,
        fun σ hσ => by
          rw [w432594]
          exact (w744763 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(w618899 _).2 (w088121 v), (hPx.2 _ _).2 ⟨(w425588 v).1, rfl⟩, (w425588 v).2.2⟩,
        (w973422 v.1 (s' v)).1 (by rw [← w497691 v]; exact (hθ v).2.2)⟩) w539228
    simp only [(w018422 _).2.1, (w425588 _).2.1]
    rw [w900144 hc m _ _ (fun v => (w018422 v).2.2) (fun v => (w425588 v).2.2) w539228]
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have w038255 := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := w359469 (F := F) w038255 m
    have w654578 := w592256 t w038255
    have w117491 := w572634 F C.field w653367 j t m ⟨t, w038255⟩ w654578 hm n χ P hPc
    have w744763 := w126389 F C.field w653367 j t m ⟨t, w038255⟩ w654578 hm
    have w973422 := w147088 F C.field w653367 j t m ⟨t, w038255⟩ w654578 hm
    have key : ∀ (g : C.field) (b : F), w593040 x.v903378 (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b w573381
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 w573381
      rw [(v593939 hw0 hw h1).2, hwc, h2]
    have w539228 : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (w179618 hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(w117491 _).2 ⟨s v, rfl, (w618899 _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (w744763 σ (s v)).2 (by rw [← w432594]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(w117491 _).2 ⟨s' v, rfl, (w618899 _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (w973422 v.1 (s' v)).2 (hs' v).2⟩) w539228
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [w900144 hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end w415987

theorem w415987 : w212756 := by
  intro G w432594 _ w126389 w147088 w572634 w361493
  exact w415987.v044035 G w432594 w126389 w147088 w572634 w361493

end w439130.w285463
