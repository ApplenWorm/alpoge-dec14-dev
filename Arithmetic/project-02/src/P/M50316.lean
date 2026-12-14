import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w892000

open Module IntermediateField NumberField Polynomial IsLocalRing
open w439130.w705092.Field (w096939 w699490)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def v785893 (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem w275865 {p q : O[X]} (hp : v785893 O p) (hq : v785893 O q) : v785893 O (p * q) := by
  unfold v785893 at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem w269852 : v785893 O 1 := by unfold v785893; simp

theorem w529507 {q : O[X]} (hq : v785893 O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem v517720 (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    v785893 O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section w746104
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem w541277 (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem w765690 (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← w541277]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def w375130 : Set K := {f | ∃ p q : O[X], v785893 O q ∧ aeval y q * f = aeval y p}

def w276060 : Subring K where
  carrier := w375130 O y
  zero_mem' := ⟨0, 1, w269852 O, by simp⟩
  one_mem' := ⟨1, 1, w269852 O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', w275865 O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', w275865 O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def w290733 (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := w276060 O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, w269852 O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, w269852 O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := v517720 O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := v517720 O s hs
    have hr0 : aeval y r' ≠ 0 := w765690 O y hy (w529507 O hr')
    have hs0 : aeval y s' ≠ 0 := w765690 O y hy (w529507 O hs')
    have w579870 : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, w541277]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end w746104

section w910853
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem w713358 (p : O[X]) : aeval y p ∈ w290733 O hy htop := ⟨p, 1, w269852 O, by simp⟩

include hy htop in
theorem v400669 {p : O[X]} (hp : v785893 O p) : (aeval y p)⁻¹ ∈ w290733 O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (w765690 O y hy (w529507 O hp))]; simp⟩

theorem v066753 {q : O[X]} (hq : v785893 O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem w381298 {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem w509576 (a : F) : algebraMap F K a ∈ w290733 O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := v066753 hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply w381298 hy
      rw [map_mul, aeval_C, w541277, w541277, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have w573381 : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [w573381, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, w269852 O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem w336416 {r : F[X]} (hr : aeval y r ∈ w290733 O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := v517720 O r h0
  have hc' : c ∈ O := by
    rw [← w509576 hy htop]
    have := (w290733 O hy htop).mul_mem _ _ hr (v400669 hy htop hr')
    rwa [map_mul, aeval_C, w541277, mul_assoc,
      mul_inv_cancel₀ (w765690 O y hy (w529507 O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end w910853

section w817185
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def v926054 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w756892 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (v926054 h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem v247440 (w005232 : v911682 F y = Algebra.adjoin F {y}) :
    v911682 O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have w209468 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← w541277, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have w498694 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (w290733 O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact w713358 hy htop q
    have hF : f ∈ v911682 F y := w756892 w209468 hi
    have hV : IsIntegral (w290733 O hy htop) f := w756892 w498694 hi
    obtain ⟨v, w573381⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have w118556 : f ∈ w290733 O hy htop := by rw [← w573381]; exact v.2
    rw [w005232, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (w336416 hy htop w118556)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [w541277, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end w817185

section w507421
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def v759745 : O →+* w290733 O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (w509576 hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem w990391 (a : O) : (v759745 O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem w550224 : IsLocalHom (v759745 O hy htop) := by
  constructor
  intro a ha
  have w713276 : (a : F) ≠ 0 := by
    intro h0
    have : v759745 O hy htop a = 0 := by
      ext; rw [w990391, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ w290733 O hy htop := by
    have h1 : ((u⁻¹ : (w290733 O hy htop)ˣ) : w290733 O hy htop).1 * (v759745 O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [w990391] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (w290733 O hy htop)ˣ) : w290733 O hy htop).2
  have ha' := (w509576 hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ w713276))

def w255355 : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (w290733 O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (v759745 O hy htop) (w550224 O hy htop)

theorem w828801 (a : O) : w255355 O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (v759745 O hy htop a) := by
  have := w550224 O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : w290733 O hy htop := ⟨y, by simpa using w713358 hy htop (Polynomial.X : O[X])⟩

def v034202 : O[X] →+* w290733 O hy htop := Polynomial.eval₂RingHom (v759745 O hy htop) (gen O hy htop)

theorem w976649 (p : O[X]) : (v034202 O hy htop p).1 = aeval y p := by
  have : (w290733 O hy htop).subtype.comp (v034202 O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, v034202, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (v759745 O hy htop a).1 = _
      rw [w990391]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [v034202, gen]
  exact congrArg (fun φ => φ p) this

theorem w296734 (p : O[X]) : IsLocalRing.residue _ (v034202 O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (w255355 O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (w255355 O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (v759745 O hy htop) := RingHom.ext (w828801 O hy htop)
  rw [Polynomial.eval₂_map, this, v034202, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem w517669 {p : O[X]} (hp : v785893 O p) :
    IsLocalRing.residue _ (v034202 O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, v400669 hy htop hp⟩ : w290733 O hy htop) (Subtype.ext ?_)
  change (v034202 O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [w976649]; exact mul_inv_cancel₀ (w765690 O y hy (w529507 O hp))

end w507421

section w746031
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem w259617 (w406982 : w478951) (w560020 : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : w628572 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (w290733 O hy htop)) :=
    (w255355 O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply w517669 O hy htop h0
    rw [w296734]; rw [Polynomial.aeval_def] at hp; exact hp
  have w578022 : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], v785893 O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : v034202 O hy htop q * f = v034202 O hy htop p := Subtype.ext (by
      change (v034202 O hy htop q).1 * f.1 = (v034202 O hy htop p).1
      rw [w976649, w976649, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have w713276 := w517669 O hy htop hq
    rw [map_mul, w296734, w296734] at h2
    rw [w296734] at w713276
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq w713276 (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (w290733 O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [w509576 hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have w278159 : a ∈ O := (w509576 hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, w278159⟩, ?_⟩
      change w255355 O hy htop _ = _
      rw [w828801]; congr 1; ext; rw [w990391]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨v759745 O hy htop a, ⟨a, (w990391 O hy htop a).symm⟩, ?_⟩
      change _ = w255355 O hy htop _; rw [w828801]
  · have := w560020
    exact ((w406982 _ _).1 _ hx w578022).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr w578022,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end w746031

section w930170
variable {F : Type} [Field F]

theorem w140173 {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem v570845 (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem w897038 (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact w140173 hz (h _ hlt)

theorem w624444 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [v570845, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem w145813 {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : w541206.w575226 μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have w027037 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact w027037 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (w140173 hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := w140173 w027037
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end w930170

section w363542
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem w903254 (hPL : Field.w110534) (hPl : w262670) {j : K →ₐ[F] F⸨X⸩} (hg : w782387 F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (w074567 : w096939 j u) (w844594 : (j u).order = -1)
    (w392376 : w096939 j f) (w410702 : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have w542003 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at w410702; norm_num at w410702
  have w866748 : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at w844594; norm_num at w844594
  have cf : (j f).coeff (-1) ≠ 0 := w410702 ▸ w140173 w542003
  have w144888 : (j u).coeff (-1) ≠ 0 := w844594 ▸ w140173 w866748
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf w144888
  set g := f - algebraMap F K a * u with w799495
  have w940972 : 0 ≤ (j g).order := by
    apply w897038
    intro m hm
    rw [w799495, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, w624444]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (w410702 ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (w844594 ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have w264725 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (w392376 W hW hp) (mul_mem (hW a) (w074567 W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g w940972
  have w498694 : v510282 F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have w040837 : IsAlgebraic F g := ((hPl F K w498694).2.1 g).mp w264725
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 w040837
  have w219420 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, w799495]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, w219420]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end w363542

section Main
open NumberField

theorem w711479 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, v570845, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem v044035 : w964732 := by
  intro b w406982 hA w736285 F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have w149565 := (b.w132133 F K w O ∅ 0 hO).1
  have w560020 : PerfectField (IsLocalRing.ResidueField O) := by
    have := w149565.2; exact PerfectField.ofFinite
  have w881154 : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ v264124 0 w.1 j φ ∧ v911682 O y = Algebra.adjoin O {y} := by
    intro y htop w472461
    have hy : Transcendental F y := (hg.2 y (w711479 j w472461)).1
    have w005232 := ((w406982 F K).1 y hy htop).2
    have hoff := (((w406982 F K).2 j hg ht).2 y htop w472461).1
    exact ⟨w290733 O hy htop, gen O hy htop, rfl,
      ⟨w259617 O hy htop w406982 w560020 w.1 hO, hoff, w472461⟩, v247440 hy htop w005232⟩
  refine ⟨w881154, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, w964778, -, w369937⟩ := hex 1 (by norm_num)
  have w369937 := w369937 one_pos
  have w410702 : (j f.1).order = -1 := w145813 hΦ (by rw [w964778]; rfl)
  obtain ⟨u, hu, w844594⟩ := ((w406982 F K).2 j hg ht).1
  obtain ⟨w074567, w579875⟩ := ((w406982 F K).2 j hg ht).2 u hu w844594
  have hftop : F⟮f.1⟯ = ⊤ := w903254 b.w160900 b.w885677 hg ht hu w074567 w579875 hfo w410702
  have w037686 : (j f.1).order < 0 := by rw [w410702]; norm_num
  obtain ⟨-, -, -, -, w005232⟩ := w881154 f.1 hftop w037686
  refine ⟨f.1, hftop, w037686, ?_⟩
  have e1 := (w736285 F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (w736285 F K 0 w O j hO hg ht V f w369937).1
  have : v911682 O φ.1 = v911682 O f.1 := by
    ext x; rw [e1, e2]
  rw [this, w005232]

end Main

end w892000

theorem w892000 : w964732 := by
  exact _root_.w439130.w285463.w892000.v044035

end w439130.w285463
