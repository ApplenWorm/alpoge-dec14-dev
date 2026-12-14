import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w958243

variable {K : Type} [Field K] {A : Subring K}

theorem w223763 [IsDedekindDomain A] (p : Ideal A) [p.IsPrime] (a b : A) :
    ∃ s c : A, s ∉ p ∧ (s * a = c * b ∨ s * b = c * a) := by
  by_cases hp : p = ⊥
  · subst hp
    by_cases hb : b = 0
    · exact ⟨1, 0, by simp, Or.inr (by simp [hb])⟩
    · exact ⟨b, a, by simpa using hb, Or.inl (mul_comm _ _)⟩
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp
      (Localization.AtPrime p)
    have key : ∀ u v : A, algebraMap A (Localization.AtPrime p) v ∣
        algebraMap A (Localization.AtPrime p) u → ∃ s c : A, s ∉ p ∧ s * u = c * v := by
      rintro u v ⟨c, hc⟩
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
      refine ⟨s, x, s.2, ?_⟩
      apply IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, hc, mul_comm (algebraMap A _ (s : A)), mul_assoc,
        IsLocalization.mk'_spec]
      ring
    rcases ValuationRing.dvd_total (algebraMap A (Localization.AtPrime p) b)
      (algebraMap A _ a) with h | h
    · obtain ⟨s, c, hs, e⟩ := key a b h
      exact ⟨s, c, hs, Or.inl e⟩
    · obtain ⟨s, c, hs, e⟩ := key b a h
      exact ⟨s, c, hs, Or.inr e⟩

theorem w068277 [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [p.IsPrime] (x : K) :
    ∃ s : A, s ∉ p ∧ ((s : K) * x ∈ A ∨ (s : K) * x⁻¹ ∈ A) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  have w055743 : (b : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  obtain ⟨s, c, hs, e | e⟩ := w223763 p a b
  · refine ⟨s, hs, Or.inl ?_⟩
    have e' : (s : K) * a = c * b := congrArg Subtype.val e
    have : (s : K) * (algebraMap A K a / algebraMap A K b) = c := by
      change (s : K) * ((a : K) / (b : K)) = c
      field_simp
      linear_combination e'
    rw [this]; exact c.2
  · by_cases ha : (a : K) = 0
    · refine ⟨s, hs, Or.inl ?_⟩
      change (s : K) * ((a : K) / (b : K)) ∈ A
      rw [ha, zero_div, mul_zero]; exact A.zero_mem
    · refine ⟨s, hs, Or.inr ?_⟩
      have e' : (s : K) * b = c * a := congrArg Subtype.val e
      have : (s : K) * (algebraMap A K a / algebraMap A K b)⁻¹ = c := by
        change (s : K) * ((a : K) / (b : K))⁻¹ = c
        field_simp
        linear_combination e'
      rw [this]; exact c.2

theorem w469782 [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [hp : p.IsPrime]
    (C M : K → Prop) (hM : ∀ a : A, a ∈ p ↔ M a)
    (hmul : ∀ y c, M y → C c → M (y * c)) (c : K) (hc : C c) :
    ∃ s : A, s ∉ p ∧ (s : K) * c ∈ A := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  by_cases h0 : c = 0
  · exact ⟨1, h1, by rw [h0, mul_zero]; exact A.zero_mem⟩
  obtain ⟨s, hs, h | h⟩ := w068277 p c
  · exact ⟨s, hs, h⟩
  · obtain ⟨t, ht⟩ : ∃ t : A, (t : K) = s * c⁻¹ := ⟨⟨_, h⟩, rfl⟩
    by_cases htp : t ∈ p
    · exfalso; apply hs
      rw [hM] at htp ⊢
      have := hmul _ c htp hc
      convert this using 1
      rw [ht]; field_simp
    · refine ⟨t, htp, ?_⟩
      have : (t : K) * c = s := by rw [ht]; field_simp
      rw [this]; exact s.2

def w842967 [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [hp : p.IsPrime] :
    ValuationSubring K where
  carrier := {x | ∃ s : A, s ∉ p ∧ (s : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    have : ((s * t : A) : K) * (x * y) = ((s : K) * x) * ((t : K) * y) := by push_cast; ring
    rw [this]; exact A.mul_mem hx hy
  one_mem' := ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    have : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
      push_cast; ring
    rw [this]; exact A.add_mem (A.mul_mem t.2 hx) (A.mul_mem s.2 hy)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp [A.zero_mem]⟩
  neg_mem' := by
    rintro x ⟨s, hs, hx⟩
    exact ⟨s, hs, by rw [mul_neg]; exact A.neg_mem hx⟩
  mem_or_inv_mem' x := by
    obtain ⟨s, hs, h | h⟩ := w068277 p x
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩

def v903378 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) : Ideal A where
  carrier := {a | W.valuation (a : K) < 1}
  add_mem' {a b} ha hb := by
    change W.valuation ((a : K) + b) < 1
    exact W.valuation.map_add_lt ha hb
  zero_mem' := by
    change W.valuation ((0 : A) : K) < 1
    simp
  smul_mem' c a ha := by
    change W.valuation ((c : K) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (h c.2))) ha

theorem w148108 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) (a : A) :
    a ∈ v903378 W h ↔ W.valuation (a : K) < 1 := Iff.rfl

theorem w365231 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) : (v903378 W h).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, w148108]
    simp
  · intro a b hab
    rw [w148108] at hab ⊢
    rw [w148108]
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have ha := le_antisymm ((W.valuation_le_one_iff _).2 (h a.2)) hc.1
    have hb := le_antisymm ((W.valuation_le_one_iff _).2 (h b.2)) hc.2
    change W.valuation ((a : K) * b) < 1 at hab
    rw [map_mul, ha, hb, mul_one] at hab
    exact lt_irrefl _ hab

theorem v049065 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) (s : A)
    (hs : W.valuation (s : K) = 1) (x : K) (hx : (s : K) * x ∈ A) : x ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := (W.valuation_le_one_iff _).2 (h hx)
  rwa [map_mul, hs, one_mul] at this

theorem v233583 [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (f : K) (hf : f ∈ W) :
    ∃ s : A, W.valuation (s : K) = 1 ∧ (s : K) * f ∈ A := by
  have := w365231 W h
  have hmul : ∀ y c : K, W.valuation y < 1 → c ∈ W → W.valuation (y * c) < 1 := by
    intro y c hy hc
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hc)) hy
  obtain ⟨s, hs, e⟩ := w469782 (v903378 W h) (· ∈ W) (fun x => W.valuation x < 1)
    (fun a => Iff.rfl) hmul f hf
  exact ⟨s, le_antisymm ((W.valuation_le_one_iff _).2 (h s.2)) (not_lt.1 hs), e⟩

theorem w741303 [IsDedekindDomain A] [IsFractionRing A K] (W₁ W₂ : ValuationSubring K)
    (h₁ : (A : Set K) ⊆ W₁) (h₂ : (A : Set K) ⊆ W₂)
    (hp : ∀ a : A, W₂.valuation (a : K) < 1 → W₁.valuation (a : K) < 1) : W₁ ≤ W₂ := by
  intro x hx
  obtain ⟨s, hs, e⟩ := v233583 W₁ h₁ x hx
  have : W₂.valuation (s : K) = 1 := le_antisymm ((W₂.valuation_le_one_iff _).2 (h₂ s.2))
    (not_lt.1 fun hlt => by have := hp s hlt; rw [hs] at this; exact lt_irrefl _ this)
  exact v049065 W₂ h₂ s this x e

theorem w640316 [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : v903378 W h ≠ ⊥ := by
  intro hb
  apply hW
  refine top_le_iff.1 (w741303 ⊤ W (fun x _ => ValuationSubring.mem_top x) h fun a ha => ?_)
  have : a ∈ v903378 W h := ha
  rw [hb, Ideal.mem_bot] at this
  subst this
  simp

theorem w630540 [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : IsDiscreteValuationRing W := by
  have := w365231 W h
  let : Algebra A W := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsLocalization.AtPrime W (v903378 W h) := by
    refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} e => ⟨1, ?_⟩⟩
    · rw [W.valuation_eq_one_iff]
      exact le_antisymm ((W.valuation_le_one_iff _).2 (h y.1.2)) (not_lt.1 y.2)
    · obtain ⟨s, hs, e⟩ := v233583 W h z z.2
      refine ⟨(⟨_, e⟩, ⟨s, fun hm => ?_⟩), ?_⟩
      · have hm' : W.valuation (s : K) < 1 := hm
        rw [hs] at hm'
        exact lt_irrefl _ hm'
      · apply Subtype.ext
        change (z : K) * s = s * z
        ring
    · have e' := congrArg Subtype.val e
      have : x = y := Subtype.ext e'
      rw [this]
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (w640316 W h hW) W

theorem w858158 [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : IsCoatom W := by
  refine ⟨hW, fun W' hlt => ?_⟩
  by_contra hW'
  have h' : (A : Set K) ⊆ W' := h.trans hlt.le
  have hsub : v903378 W' h' ≤ v903378 W h := by
    intro a ha
    rw [w148108] at ha ⊢
    by_contra hn
    have h1 : W.valuation (a : K) = 1 :=
      le_antisymm ((W.valuation_le_one_iff _).2 (h a.2)) (not_lt.1 hn)
    have ha0 : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (a : K)⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have hle := (W'.valuation_le_one_iff _).2 (hlt.le hinv)
    have : W'.valuation ((a : K) * (a : K)⁻¹) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) ha
    rw [mul_inv_cancel₀ ha0, map_one] at this
    exact lt_irrefl _ this
  have := w365231 W' h'
  have hmax := (w365231 W' h').isMaximal (w640316 W' h' hW')
  have heq := hmax.eq_of_le (w365231 W h).ne_top hsub
  have hle : W' ≤ W := w741303 W' W h' h fun a ha => by
    rw [← w148108 W h, ← heq] at ha
    exact ha
  exact absurd hlt (not_lt_of_ge hle)

theorem v327114 [IsDedekindDomain A] [IsFractionRing A K] (f : K) :
    {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A f
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have w791419 : (b : K) ≠ 0 := fun e => w055743 (Subtype.ext e)
  let g : ValuationSubring K → Set A := fun W => {x : A | W.valuation (x : K) < 1}
  refine Set.Finite.of_finite_image (f := g) ?_ ?_
  · refine ((Ideal.finite_factors (I := Ideal.span {b}) ?_).image
      fun v : IsDedekindDomain.HeightOneSpectrum A => (v.asIdeal : Set A)).subset ?_
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact w055743
    · rintro _ ⟨W, ⟨hA, hf⟩, rfl⟩
      have hW : W ≠ ⊤ := fun e => hf (e ▸ ValuationSubring.mem_top _)
      refine ⟨⟨v903378 W hA, w365231 W hA, w640316 W hA hW⟩, ?_, rfl⟩
      change v903378 W hA ∣ Ideal.span {b}
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, w148108]
      by_contra hn
      apply hf
      have h1 : W.valuation (b : K) = 1 :=
        le_antisymm ((W.valuation_le_one_iff _).2 (hA b.2)) (not_lt.1 hn)
      apply v049065 W hA b h1
      change (b : K) * ((a : K) / (b : K)) ∈ A
      rw [show (b : K) * ((a : K) / (b : K)) = a by field_simp]
      exact a.2
  · rintro W₁ ⟨h₁, -⟩ W₂ ⟨h₂, -⟩ e
    apply le_antisymm
    · refine w741303 W₁ W₂ h₁ h₂ fun a ha => ?_
      have : a ∈ g W₂ := ha
      rw [← e] at this
      exact this
    · refine w741303 W₂ W₁ h₂ h₁ fun a ha => ?_
      have : a ∈ g W₁ := ha
      rw [e] at this
      exact this

theorem v417229 [IsDedekindDomain A] [IsFractionRing A K] (C : Subring K) (hAC : A ≤ C) (f : K)
    (hf : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C := by
  let J : Ideal C :=
    { carrier := {c | (c : K) * f ∈ C}
      add_mem' := fun {x y} hx hy => by
        change ((x : K) + y) * f ∈ C
        rw [add_mul]
        exact C.add_mem hx hy
      zero_mem' := by
        change ((0 : C) : K) * f ∈ C
        simp [C.zero_mem]
      smul_mem' := fun c x hx => by
        change ((c : K) * x) * f ∈ C
        rw [mul_assoc]
        exact C.mul_mem c.2 hx }
  by_cases w513829 : J = ⊤
  · have : (1 : C) ∈ J := w513829 ▸ Submodule.mem_top
    change ((1 : C) : K) * f ∈ C at this
    simpa using this
  obtain ⟨m, hm, w812727⟩ := Ideal.exists_le_maximal J w513829
  have := hm.isPrime
  let p : Ideal A := m.comap (Subring.inclusion hAC)
  have hsub : (C : Set K) ⊆ w842967 p := by
    intro c hc
    exact w469782 p (· ∈ C) (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ m)
      (fun a => ⟨fun ha => ⟨hAC a.2, ha⟩, fun ⟨_, ha⟩ => ha⟩)
      (fun y c ⟨hy, w895458⟩ hc => ⟨C.mul_mem hy hc, m.mul_mem_right ⟨c, hc⟩ w895458⟩) c hc
  have hfv : f ∈ w842967 p := hf _ hsub
  obtain ⟨s, hs, e⟩ := hfv
  exfalso
  apply hs
  change Subring.inclusion hAC s ∈ m
  apply w812727
  change (s : K) * f ∈ C
  exact hAC e

end w958243

theorem w958243 : w654132 := by
  intro K _ A hD hF
  refine ⟨fun C hAC f hf => w958243.v417229 C hAC f hf, w958243.v327114,
    fun W h => ⟨fun f hf => ?_, fun hW =>
      ⟨w958243.w630540 W h hW, w958243.w858158 W h hW⟩⟩⟩
  obtain ⟨s, hs, e⟩ := w958243.v233583 W h f hf
  exact ⟨s, s.2, hs, e⟩

end w439130.w285463
