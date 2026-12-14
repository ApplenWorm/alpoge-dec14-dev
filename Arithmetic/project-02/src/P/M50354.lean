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

namespace w907240

def w187391 : Subring (Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 0, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  zero_mem' := ⟨0, MeromorphicAt.const 0 0, Germ.coe_zero⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem w817704 (g : Germ (𝓝[≠] (0 : ℂ)) ℂ) :
    g ∈ w187391 ↔ ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g :=
  Iff.rfl

theorem v623493 {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((Germ.coe_eq.2 (h0 : f =ᶠ[𝓝[≠] (0 : ℂ)] 0)).trans Germ.coe_zero) h
  · exact h0

instance : Inv w187391 :=
  ⟨fun x => ⟨x.1⁻¹, by
    obtain ⟨f, hf, h⟩ := (w817704 _).1 x.2
    exact ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, h]⟩⟩⟩

theorem v889666 (x : w187391) : (x⁻¹).1 = x.1⁻¹ := rfl

theorem w940078 (a : w187391) (ha : a ≠ 0) {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = a.1) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
  v623493 hf (by rw [h]; exact fun h' => ha (Subtype.ext h'))

instance : Field w187391 where
  __ := (inferInstance : CommRing w187391)
  inv := fun x => x⁻¹
  exists_pair_ne := ⟨0, 1, fun h =>
    zero_ne_one (congrArg Subtype.val h : (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1)⟩
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, hf, h⟩ := (w817704 _).1 a.2
    apply Subtype.ext
    show a.1 * a.1⁻¹ = 1
    rw [← h, ← Germ.coe_inv, ← Germ.coe_mul, ← Germ.coe_one]
    apply Germ.coe_eq.2
    filter_upwards [w940078 a ha hf h] with z hz
    simp [hz]
  inv_zero := by
    apply Subtype.ext
    show (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ)⁻¹ = 0
    rw [← Germ.coe_zero, ← Germ.coe_inv]
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero w187391 := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h2 : (n : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := congrArg Subtype.val hn
  rw [← Germ.natCast_def] at h2
  have h3 : ((n : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := h2
  exact_mod_cast Germ.const_inj.1 h3

def w999897 : ValuationSubring w187391 where
  carrier := {a | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)}
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f * g, hf.mul hg, by rw [Germ.coe_mul, ← ha, ← hb]; rfl⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one.symm⟩
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f + g, hf.add hg, by rw [Germ.coe_add, ← ha, ← hb]; rfl⟩
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨-f, hf.neg, by rw [Germ.coe_neg, ← ha]; rfl⟩
  mem_or_inv_mem' := by
    intro a
    obtain ⟨f, hf, h⟩ := (w817704 _).1 a.2
    by_cases ha : a = 0
    · left
      rw [ha]
      exact ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
    have w713276 := w940078 a ha hf h
    have htop : meromorphicOrderAt f 0 ≠ ⊤ := fun ht =>
      ((w713276.and (meromorphicOrderAt_eq_top_iff.1 ht)).exists).elim fun z hz => hz.1 hz.2
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    rcases le_or_gt 0 n with w143865 | w143865
    · left
      lift n to ℕ using w143865
      refine ⟨fun z => z ^ n * g z, (analyticAt_id.pow n).mul hg, ?_⟩
      rw [← h]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      rw [hz]
      simp
    · right
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      refine ⟨fun z => z ^ m * (g z)⁻¹, (analyticAt_id.pow m).mul (hg.inv hg0), ?_⟩
      show a.1⁻¹ = _
      rw [← h, ← Germ.coe_inv]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      simp only [Pi.inv_apply, hz, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, mul_inv,
        inv_inv]

theorem w199550 (a : w187391) :
    a ∈ w999897 ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  Iff.rfl

theorem w334733 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g) : f 0 = g 0 := by
  have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Germ.coe_eq.1 h).symm
  exact tendsto_nhds_unique h1 h2

def w880267 (a : w999897) : ℂ := ((w199550 _).1 a.2).choose 0

theorem w654972 (a : w999897) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (h : (a : w187391).1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)) : w880267 a = f 0 := by
  have hs := ((w199550 _).1 a.2).choose_spec
  exact w334733 hs.1 hf (hs.2.symm.trans h)

def ev : w999897 →+* ℂ where
  toFun := w880267
  map_one' := w654972 1 1 analyticAt_const Germ.coe_one.symm
  map_mul' a b := by
    obtain ⟨f, hf, ha⟩ := (w199550 _).1 a.2
    obtain ⟨g, hg, hb⟩ := (w199550 _).1 b.2
    rw [w654972 a f hf ha, w654972 b g hg hb]
    exact w654972 (a * b) (f * g) (hf.mul hg) (by rw [Germ.coe_mul, ← ha, ← hb]; rfl)
  map_zero' := w654972 0 0 analyticAt_const Germ.coe_zero.symm
  map_add' a b := by
    obtain ⟨f, hf, ha⟩ := (w199550 _).1 a.2
    obtain ⟨g, hg, hb⟩ := (w199550 _).1 b.2
    rw [w654972 a f hf ha, w654972 b g hg hb]
    exact w654972 (a + b) (f + g) (hf.add hg) (by rw [Germ.coe_add, ← ha, ← hb]; rfl)

theorem w538335 : (⟨(id : ℂ → ℂ), id, MeromorphicAt.id 0, rfl⟩ : w187391) ≠ 0 := by
  intro h
  have h1 : (id : ℂ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    Germ.coe_eq.1 ((congrArg Subtype.val h).trans Germ.coe_zero.symm)
  obtain ⟨z, w922698, hz2⟩ := (h1.and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hz2 (by simpa using w922698)

end w907240

theorem w907240 : w927501 :=
  ⟨{ K := w907240.w187391
     field := inferInstance
     char := inferInstance
     ι := w907240.w187391.subtype
     range := fun f => by
       constructor
       · rintro ⟨a, ha⟩
         obtain ⟨g, hg, h⟩ := (w907240.w817704 _).1 a.2
         exact hg.congr (Germ.coe_eq.1 (h.trans ha))
       · intro hf
         exact ⟨⟨(f : Germ (𝓝[≠] (0 : ℂ)) ℂ), f, hf, rfl⟩, rfl⟩
     O := w907240.w999897
     mem := fun a => Iff.rfl
     s := Units.mk0 _ w907240.w538335
     coord := rfl
     ev := w907240.ev
     value := fun a f hf h => w907240.w654972 a f hf h }⟩

end w439130.w705092.w541206.w676963
