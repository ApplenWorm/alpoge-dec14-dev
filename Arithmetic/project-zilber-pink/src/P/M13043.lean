import P.M17130
import P.M02833
import P.M53587

set_option autoImplicit false

noncomputable section
namespace w810138.w527224.w497977
open w810138.w250134 MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def w482091 (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem w146092 (i : σ) : w482091 T (X i) = T i := by simp [w482091]

@[simp] theorem w943288 (q : ℚ) : w482091 T (C q) = q := by simp [w482091]

theorem w013606 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : w482091 T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [w943288]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, w146092]; exact mul_mem hp (h1 i)

theorem w021587 {a : L} : a ∈ w377109 T ↔ (w482091 T).IsIntegralElem a := by
  rw [w160371, w912447]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (w013606 O h1 h2)⟩

theorem v849161 {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem w520026 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem w353934 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def w721339 (T : σ → L) : MvPolynomial σ ℚ →+* w377109 T := (w482091 T).codRestrict _ (w013606 _ (w113124 T) (w058158 T))

theorem w331047 : (w721339 T).IsIntegral := fun a =>
  w520026 (i := (w377109 T).subtype) Subtype.val_injective (w021587.1 a.2)

theorem w289377 {F : Type} [Field F] [CharZero F] (φ : w377109 T →+* F) :
    φ.comp (w721339 T) = w482091 fun i => val φ (T i) :=
  v849161 fun i => by
    rw [w146092, w273828 φ (w113124 T i)]
    exact congrArg φ (Subtype.ext (w146092 i))

theorem w404673 {F : Type} [Field F] [CharZero F] (φ : w377109 T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (w482091 T f) = w482091 (fun i => val φ (T i)) f := by
  rw [← w289377]; exact w273828 φ (w721339 T f).2

theorem w766869 {F : Type} [Field F] [CharZero F] (φ : w377109 T →+* F) {a : L} (ha : a ∈ w377109 T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (w482091 T) a = 0) :
    p.eval₂ (w482091 fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (w721339 T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (w721339 T) (w377109 T).subtype _).trans h)
  rw [← w289377, w273828 φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem w498144 {a : L} (h : IsAlgebraic ℚ a) : a ∈ w377109 T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact w691011 (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact w058158 T _)
    (by rwa [Polynomial.eval_map])

theorem w744467 {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem w599980 {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : w377109 T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ w377109 T, j a = val φ a := by
  have hinj : Function.Injective φ := w744467 w331047 φ (by rw [w289377]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ w377109 T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (w721339 T f).2
  haveI : IsFractionRing (w377109 T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, w691011 (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [w273828 φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem w216211 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem w296037 {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (w482091 T)).IsIntegralElem x) :
    ∃ a ∈ w377109 T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (w482091 T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, w021587.2 (w520026 j.injective h), rfl⟩

theorem w240783 {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[v436134 T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (v436134 T) L) = j.comp (algebraMap (v436134 T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := w216211 j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := v436134 T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (v436134 T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[v436134 T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem w770869 (hE : w745613) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (w500984 : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp w500984 = j.comp (w482091 T)) :
    (∀ b, w500984.IsIntegralElem b → ∃ a ∈ w377109 T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : w377109 T →+* ℂ,
      ∀ b, w500984.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, w500984.IsIntegralElem b → ∃ a ∈ w377109 T, j a = e₀ b := fun b hb => w296037 j (hj ▸ w353934 e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := w500984.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let w481528 : MvPolynomial σ ℚ →+* B := w500984.codRestrict B fun f => w500984.isIntegralElem_map
  have hB : w481528.IsIntegral := fun b => w520026 (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := w744467 hB _ (by
    show Function.Injective (e₀.comp w500984)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (w377109 T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := w216211 _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp w481528 = w721339 T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (w377109 T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top w481528 ι (hc ▸ w331047)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, w273828 ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem w768967 {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (w500984 : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, w500984.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    w500984.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine w520026 (i := i) (IsFractionRing.injective _ _) ((w912447 _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((w912447 _).1 (w353934 i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end w810138.w527224.w497977
