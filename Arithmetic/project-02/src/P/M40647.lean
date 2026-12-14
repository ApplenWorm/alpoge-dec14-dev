import P.M98757

noncomputable section

namespace w439130.w893729.v287062

open w285463 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace w446475

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev w430843 : k[X][X] := Polynomial.X ^ 2 - C A

lemma w562166 : (w430843 A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma w202383 : (w430843 A).natDegree = 2 := natDegree_X_pow_sub_C

lemma w126973 (z : AdjoinRoot (w430843 A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ w430843 A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (w562166 A)
    rw [degree_eq_natDegree (w562166 A).ne_zero, w202383] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ w430843 A).coeff 0, (h %ₘ w430843 A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (w430843 A) h = AdjoinRoot.mk (w430843 A) (h %ₘ w430843 A) := by
    conv_lhs => rw [← modByMonic_add_div h (w430843 A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma w015214 {P Q : k[X]}
    (h : AdjoinRoot.of (w430843 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (w430843 A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (w562166 A).ne_zero, w202383]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma w327988 : AdjoinRoot.root (w430843 A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := w430843 A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma w795768 (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (w430843 A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := w126973 A z
  have e : (AdjoinRoot.of (w430843 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (w430843 A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := w327988 A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (w430843 A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := w015214 A hz
  have w186242 : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h w186242
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end w446475

namespace w446475

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma w063087 (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma w051890 (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← w063087]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma w381298 (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra w713276
    exact hx ⟨_, w713276, by rw [w063087]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma v584265 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (w381298 hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (w051890 p)) (w051890 q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨w381298 hx h, rfl⟩

end Basic

end w446475

namespace w446475

section w289150
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def w902835 (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    v911682 O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def v225910 (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    v911682 O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma w219833 (p : O[X]) : ((aeval (w902835 hrep) p : v911682 O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : v911682 O x) :
    ∃ p q : O[X], b = aeval (w902835 hrep) p + aeval (w902835 hrep) q * v225910 hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [w219833, h, v225910])⟩

lemma w390993 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (w902835 hrep) p + aeval (w902835 hrep) q * v225910 hrep = 0) : p = 0 ∧ q = 0 := by
  refine v584265 hx hy ?_
  have := congrArg Subtype.val h
  simpa [w219833, v225910] using this

lemma w676828 {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : v225910 hrep ^ 2 = aeval (w902835 hrep) a := by
  apply Subtype.ext
  simp [w219833, v225910, h, w063087]

def val : Fin 2 → v911682 O x := ![v225910 hrep, w902835 hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma w796670 (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (w902835 hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma v403300 : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, w796670]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end w289150

end w446475

namespace w446475

section w294455
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma v933488 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, w796670]
    simp [val, w676828 hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, w796670] at h0
    obtain ⟨rfl, rfl⟩ := w390993 hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def w063158 (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (v911682 O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (v403300 hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (v933488 hrep hx hy h2).symm

lemma v511422 (p : MvPolynomial (Fin 2) O) :
    w439130.w285463.w094155 (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold w439130.w285463.w094155
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end w294455

end w446475

namespace w446475

section w132905
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (v911682 O x) (v911682 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (w439130.w285463.w094155 (fun _ : Fin 1 => rel a) p))
include hδ

lemma w415734 : δ (v225910 hrep) = -aeval (w902835 hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [v511422, map_sub, map_neg, map_mul, w796670] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma w381445 : δ (w902835 hrep) = -(2 * v225910 hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [v511422] at this
  simpa [val, w796670, MvPolynomial.pderiv_X] using this

lemma w868430 (b : v911682 O x) : δ b ∈ Ideal.span {v225910 hrep, aeval (w902835 hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := v403300 hrep b
  rw [hδ, v511422, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, w796670, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma v735193 (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {v225910 hrep, aeval (w902835 hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact w868430 hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : v225910 hrep = -(algebraMap O (v911682 O x) (u⁻¹ : Oˣ)) * δ (w902835 hrep) := by
        rw [w381445 hrep hδ]
        have : algebraMap O (v911682 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (v911682 O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(v225910 hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (w902835 hrep) (derivative a) = -δ (v225910 hrep) := by rw [w415734 hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end w132905

end w446475

namespace w446475

section w647378
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let w214311 : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (v225910 hrep).2⟩
  classical
  refine ⟨⟨{1, w214311}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, w214311]

lemma w348245 (hd : adjoin F {x, y} = ⊤) : IsFractionRing (v911682 O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (v911682 O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (v911682 O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (v911682 O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (v911682 O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (v911682 O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (w902835 hrep).2, Subfield.subset_closure (v225910 hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (v911682 O x : Set K), w ∈ v911682 O x := by
    intro w hw
    exact (Subring.closure_le (t := (v911682 O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end w647378

end w446475

namespace w446475

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def w530200 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : v911682 O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [v933488 hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (v403300 hrep)).symm.toAlgHom

lemma w134696 {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    w530200 hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (v403300 hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [w530200, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma w594715 {T : Type} [CommRing T] [Algebra O T] (f g : v911682 O x →ₐ[O] T)
    (h0 : f (v225910 hrep) = g (v225910 hrep)) (h1 : f (w902835 hrep) = g (w902835 hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := v403300 hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma w508152 : v225910 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma w204878 : w902835 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end w446475

namespace w446475

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma v597120 (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (v911682 O x ⧸ Ideal.span {v225910 hrep, aeval (w902835 hrep) (derivative a)}) := by
  set J := Ideal.span {v225910 hrep, aeval (w902835 hrep) (derivative a)} with w513829
  let φ : O[X] →ₐ[O] v911682 O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (w902835 hrep))
  have w100784 : v225910 hrep ∈ J := Ideal.subset_span (by simp)
  have w213934 : aeval (w902835 hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (v225910 hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 w100784
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (w902835 hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := w676828 hrep h2
      obtain ⟨h0, -⟩ := w390993 hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : v911682 O x) * hcd + aeval (w902835 hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← w676828 hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J w100784 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 w213934
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (v911682 O x) (v911682 O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (w439130.w285463.w094155 (fun _ : Fin 1 => rel a) p))

include hδ in
lemma w925619 (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : v911682 O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (v225910 hrep) = 0 := by
  have := hp (w902835 hrep)
  rw [w381445 hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have w186242 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left w186242

include hx hy h2 hδ in
lemma v566686 (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : v911682 O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, w530200 hrep hx hy h2 _ (hc c) (w902835 hrep) = c.1 := by
    intro c; rw [w204878 hrep, w134696]; simp
  have w924030 : ∀ c, w530200 hrep hx hy h2 _ (hc c) (v225910 hrep) = 0 := by
    intro c; rw [w508152 hrep, w134696]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (w902835 hrep), ?_, ?_⟩
    invFun := fun c => ⟨w530200 hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← w676828 hrep h2, map_pow, w925619 hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (v225910 hrep)
    rwa [w415734 hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {v225910 hrep, aeval (w902835 hrep) (derivative a)} ≤
        RingHom.ker (w530200 hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨w924030 c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (w868430 hrep hδ b)
  · intro p
    apply Subtype.ext
    apply w594715 hrep
    · rw [w924030, w925619 hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end w446475

namespace w446475

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ v911682 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma v040221 (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] v911682 O x) := by
  set A : k[X] := a.map (algebraMap O k) with w948971
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [w948971, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have w186242 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := w795768 A hA w186242
  have w493827 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have w772803 : aeval (AdjoinRoot.of (w430843 A) Polynomial.X) a = AdjoinRoot.of (w430843 A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← w493827,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (w430843 A), AdjoinRoot.of (w430843 A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (w430843 A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [w772803, w327988]
  let w677412 := w530200 hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] v911682 O x →ₐ[k] AdjoinRoot (w430843 A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) w677412 (fun _ _ => Commute.all _ _)
  have w795795 : (w430843 A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] w902835 hrep) : k[X] →ₐ[k] k ⊗[O] v911682 O x)
      ((1 : k) ⊗ₜ[O] v225910 hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [w493827,
      show ((1 : k) ⊗ₜ[O] w902835 hrep) = Algebra.TensorProduct.includeRight (w902835 hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← w676828 hrep h2, map_pow]
    rfl
  let w306442 : AdjoinRoot (w430843 A) →ₐ[k] k ⊗[O] v911682 O x :=
    AdjoinRoot.liftAlgHom (w430843 A) (aeval ((1 : k) ⊗ₜ[O] w902835 hrep)) ((1 : k) ⊗ₜ[O] v225910 hrep)
      w795795
  have e : w306442.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply w594715 hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] v225910 hrep) = w677412 (v225910 hrep) by simp [Ψ]]
      rw [show w677412 (v225910 hrep) = AdjoinRoot.root (w430843 A) by
        simp only [w677412]; rw [w508152 hrep, w134696]; simp]
      simp [w306442]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] w902835 hrep) = w677412 (w902835 hrep) by simp [Ψ]]
      rw [show w677412 (w902835 hrep) = AdjoinRoot.of (w430843 A) Polynomial.X by
        simp only [w677412]; rw [w204878 hrep, w134696]; simp]
      simp [w306442]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg w306442 h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end w446475

theorem w446475 : w795358 := by
  intro w513829 w054985 F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => w054985 F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := w513829 O (v911682 O x) 1 (w446475.w063158 hrep hx hy hy2)
  have w472162 : ∀ p, δ (MvPolynomial.aeval (w446475.val hrep) p) =
      MvPolynomial.aeval (w446475.val hrep)
        (w439130.w285463.w094155 (fun _ : Fin 1 => w446475.rel a) p) := hδ
  refine ⟨w446475.fin hrep, w446475.w348245 hrep hadj,
    fun k _ _ => w446475.v040221 hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => w446475.v566686 hrep hx hy hy2 w472162 h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : v911682 O x) * w446475.v225910 hrep = 0 := by
      have := w446475.w381445 hrep w472162
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (v911682 O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (v911682 O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : w446475.v225910 hrep = 0 := by
      calc w446475.v225910 hrep
          = (algebraMap O (v911682 O x) (u⁻¹ : Oˣ) * 2) * w446475.v225910 hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (v911682 O x) (u⁻¹ : Oˣ) * (2 * w446475.v225910 hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold w439130.w285463.w300133
    rw [w446475.v735193 hrep w472162 h2u]
    exact w446475.v597120 hrep hx hy hy2 hU

end w439130.w893729.v287062
