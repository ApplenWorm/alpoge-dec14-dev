import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w656971
open IsDedekindDomain

section w483981
variable {O : Type} [CommRing O] (G₀ : O[X])

def w098123 : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (w098123 G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [w098123, h])

lemma v493584 (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma v220345 (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma v546522 (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma w284869 : (w098123 G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma w749785 : (w098123 G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma v153612 (r : AdjoinRoot (w098123 G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ w098123 G₀).coeff 0, (p %ₘ w098123 G₀).coeff 1, ?_⟩
  have w713276 : w098123 G₀ ≠ 1 := by
    intro h; have := w749785 G₀; rw [h] at this; simp at this
  have w795580 : (p %ₘ w098123 G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (w284869 G₀) w713276
    rw [w749785] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one w795580
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ w098123 G₀, ?_⟩
  have := modByMonic_add_div p (w098123 G₀)
  linear_combination (-1 : O[X][X]) * this

end w483981

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def v121055 : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (w107972 : ∀ f : K, f ∈ v121055 φ ψ ∨ f⁻¹ ∈ v121055 φ ψ)

def w920045 : ValuationSubring K := { v121055 φ ψ with mem_or_inv_mem' := w107972 }

lemma v256170 {f : K} : f ∈ w920045 w107972 ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def w583207 (f : w920045 w107972) : L :=
  ψ ((v256170 w107972).1 f.2).choose / ψ ((v256170 w107972).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma w507529 {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma w256488 (f : w920045 w107972) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    w583207 w107972 f = ψ a / ψ b := by
  have hs := ((v256170 w107972).1 f.2).choose_spec.choose_spec
  exact w507529 hφ hs.1 hs.2 hb h

def w687699 : w920045 w107972 →+* L where
  toFun := w583207 w107972
  map_one' := by rw [w256488 w107972 hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [w256488 w107972 hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (v256170 w107972).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (v256170 w107972).1 f'.2
    rw [w256488 w107972 hφ f hb h, w256488 w107972 hφ f' hb' h',
      w256488 w107972 hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (v256170 w107972).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (v256170 w107972).1 f'.2
    rw [w256488 w107972 hφ f hb h, w256488 w107972 hφ f' hb' h',
      w256488 w107972 hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma w135417 (a : R) (hm : φ a ∈ w920045 w107972) : w687699 w107972 hφ ⟨φ a, hm⟩ = ψ a := by
  change w583207 w107972 _ = _
  rw [w256488 w107972 hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma w356003 (ℓ : L) (hℓ : ℓ ∈ (w687699 w107972 hφ).range) : ℓ⁻¹ ∈ (w687699 w107972 hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (v256170 w107972).1 f.2
  change (w583207 w107972 f)⁻¹ ∈ _
  rw [w256488 w107972 hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ w920045 w107972 := (v256170 w107972).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change w583207 w107972 _ = _
  rw [w256488 w107972 hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section w877358
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma w696531 (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev w580973 : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (w580973 w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev v163401 : ring w →+* w580973 w := IsLocalRing.residue _

lemma w412602 (a : ring w) : v163401 w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, w696531] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma v517720 (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (v163401 w) ≠ 0 ∨ Q.map (v163401 w) ≠ 0) := by
  classical
  have w713276 : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) w713276
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [w696531, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (v163401 w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end w877358

lemma w557755 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem v044035 : w137502 := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have w314700 := b.w520818
  have w831843 := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨w279899, w839285, w921596⟩ := hG F hNF
  have w368485 : (N : w580973 w) ≠ 0 := by
    rw [← map_intCast (v163401 w), Ne, w412602, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨w406805, w435178, w273879⟩ := hG (w580973 w) w368485
  obtain ⟨L, _, _, w698452, yb, w954584⟩ := w314700 (w580973 w) (G.map (Int.castRingHom _))
  have w251262 := w831843 F K _ x y w279899 w839285 w921596 hH
  have w784424 := w831843 (w580973 w) L _ w698452 yb w406805 w435178 w273879 w954584
  let w167957 : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (w580973 w) L).comp (v163401 w)
  have hy : y ^ 2 = eval₂ i x w167957 := by rw [hH.2.1, aeval_def, w557755, w557755]
  have hyb : yb ^ 2 = eval₂ j w698452 w167957 := by rw [w954584.2.1, aeval_def, w557755, w557755]
  obtain ⟨φ, w366310⟩ : ∃ φ, φ = lift w167957 i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, w572745⟩ : ∃ ψ, ψ = lift w167957 j w698452 yb hyb := ⟨_, rfl⟩
  have w906119 : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [w366310, v493584, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have w509672 : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval w698452 (P.map (v163401 w)) + aeval w698452 (Q.map (v163401 w)) * yb := by
    intro P Q; rw [w572745, v493584, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [w366310, v220345, eval₂_C]; rfl
  have w363611 : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (w580973 w) L (v163401 w o) := by
    intro o; rw [w572745, v220345, eval₂_C]; rfl
  have w249483 : φ (AdjoinRoot.of _ X) = x := by rw [w366310, v220345, eval₂_X]
  have w727592 : ψ (AdjoinRoot.of _ X) = w698452 := by rw [w572745, v220345, eval₂_X]
  have w126268 : φ (AdjoinRoot.root _) = y := by rw [w366310, v546522]
  have w566468 : ψ (AdjoinRoot.root _) = yb := by rw [w572745, v546522]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := v153612 w167957 r
    rw [w906119] at hr
    obtain ⟨hP, hQ⟩ := w251262.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have w501195 : ∀ P Q : (ring w)[X], P.map (v163401 w) ≠ 0 ∨ Q.map (v163401 w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [w509672] at h0
    obtain ⟨h1, h2⟩ := w784424.2.1 _ _ h0
    tauto
  have w269974 : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [w906119, hp, hq]; simp only [map_mul, aeval_C]; ring
  have w107972 : ∀ f : K, f ∈ v121055 φ ψ ∨ f⁻¹ ∈ v121055 φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, w596599⟩, -⟩ := w251262.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at w596599
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at w596599
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, w612204⟩ := v517720 w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, w895930⟩ := v517720 w p q hpq
    have e1 := w269974 s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := w269974 p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have w706451 : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := w596599
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff w706451]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (w696531 w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), w501195 _ _ w612204, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (w696531 w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), w501195 _ _ w895930, ?_⟩
      have w982931 : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ w982931, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ w920045 w107972 := fun r => (v256170 w107972).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ w920045 w107972 ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : v163401 w ⟨a⁻¹, (w696531 w _).2 hlt'.le⟩ = 0 := (w412602 w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (w696531 w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, w363611, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (w696531 w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := w687699 w107972 hφ
  have w207258 : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => w135417 w107972 hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (w580973 w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [w207258, w363611]⟩ }
    let E : IntermediateField (w580973 w) L :=
      S.toIntermediateField (fun ℓ hℓ => w356003 w107972 hφ ℓ hℓ)
    have hE : adjoin (w580973 w) {w698452, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [w207258, w727592]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [w207258, w566468]⟩
    rw [w954584.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ w920045 w107972 := w249483 ▸ hmem _
  have w992962 : ρ ⟨x, hx⟩ = w698452 := by
    have : (⟨x, hx⟩ : w920045 w107972) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext w249483.symm
    rw [this, w207258, w727592]
  have hy' : y ∈ w920045 w107972 := w126268 ▸ hmem _
  have w046161 : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : w920045 w107972) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext w126268.symm
    rw [this, w207258, w566468]
  refine ⟨w920045 w107972, w580973 w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, w368485, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (w696531 w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (w696531 w _).2 hwa⟩).symm :)
      rw [this, w207258, w363611]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [w207258, w363611]
  · rw [w992962]
    rintro ⟨c, hc⟩
    exact w954584.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [w992962, w784424.1, w251262.1]
  · rw [w992962, w046161]
    exact w954584

end w656971

theorem w656971 : w137502 := by
  exact w656971.v044035

end w439130.w705092.w113691
