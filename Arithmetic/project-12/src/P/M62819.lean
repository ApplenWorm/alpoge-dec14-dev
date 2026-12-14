module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 NumberField Polynomial

namespace w890912

theorem w360072 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]

theorem w622169 (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (w080701.w702044 p)).coeff 0 = (n : w080701.w702044 p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) n

theorem w473124 (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (w080701.w702044 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [w622169]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p n).1 h0)

theorem w644189 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (w080701.w702044 p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (w080701.w702044 p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (w080701.w702044 p)
    rw [h] at h1
    simp at h1
  have w952903 : IsUnit (m : WittVector p (w080701.w702044 p)) := by
    have := w473124 p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [w952903.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1

end w890912

namespace w890912

theorem w976991 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w942775 F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → w080701.w702044 p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have w703701 : (Δ : w080701.w702044 p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.w096180
  have w197245 : ∀ a : w080701.w702044 p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : w080701.w702044 p) = 0 := by simpa [ha, hd] using h1.symm
    exact w703701 h2
  set fb := f.map (algebraMap ℤ (w080701.w702044 p)) with hfb
  have w295639 : fb.Monic := hT.monic.map _
  have w795580 : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.w351132
  have hcard : fb.roots.card = d := by
    rw [← w795580]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (w080701.w702044 p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : w080701.w702044 p)⁻¹ * C (algebraMap ℤ (w080701.w702044 p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ w703701, C_1]
    refine ⟨C (Δ : w080701.w702044 p)⁻¹ * A.map (algebraMap ℤ (w080701.w702044 p)),
      C (Δ : w080701.w702044 p)⁻¹ * B.map (algebraMap ℤ (w080701.w702044 p)), ?_⟩
    linear_combination (C (Δ : w080701.w702044 p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots w295639.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : w080701.w702044 p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, w197245 _ hm⟩

theorem w000747 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w942775 F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.w351132
    rw [h1, natDegree_one] at this
    omega
  have hlt : (h %ₘ f).natDegree < d := hT.w351132 ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (h %ₘ f).coeff i) hsum.symm
  have hr0 : h %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]

def w393044 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

theorem w794332 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    w393044 co 0 = 0 := by simp [w393044]

theorem w566567 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    w393044 co (x + y) = w393044 co x + w393044 co y := by
  simp [w393044, Finset.sum_add_distrib, add_mul]

theorem w134487 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (w393044 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [w393044]

theorem w627507 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w942775 F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (w393044 co x) = (Δ : 𝓞 F) * x := by
  rw [w134487, hT.coord]
  simp [zsmul_eq_mul]

def w925276 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (w393044 co 1) = 1)
    (hm : ∀ x y, u * aeval β (w393044 co (x * y)) = u * aeval β (w393044 co x) * (u * aeval β (w393044 co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (w393044 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [w794332]
  map_add' x y := by simp [w566567, mul_add]

theorem w999838 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : w925276 co u β h1 hm x = u * aeval β (w393044 co x) := rfl

end w890912

namespace w890912

theorem w789972 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w942775 F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y

end w890912

open w890912 in
theorem w656322 : w866732 := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, w811903, ha⟩ := w976991 hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have w986570 : Function.Injective α := fun i j h => w811903 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (w080701.w702044 p)) := w473124 p Δ hΔ
  set u : WittVector p (w080701.w702044 p) := ↑hu.unit⁻¹
  have w913504 : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (w080701.w702044 p)) * aeval (α i) (w393044 co (x * y)) =
      aeval (α i) (w393044 co x) * aeval (α i) (w393044 co y) := by
    intro i x y
    have := w000747 hT (α i) (hα i).1 (C Δ * w393044 co (x * y) - w393044 co x * w393044 co y) (by
      simp only [map_sub, map_mul, aeval_C, w627507 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have w313712 : ∀ i, aeval (α i) (w393044 co 1) = (Δ : WittVector p (w080701.w702044 p)) := by
    intro i
    have := w000747 hT (α i) (hα i).1 (w393044 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, w627507 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p)) := fun i =>
    w925276 co u (α i) (by rw [w313712]; exact w913504) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (w393044 co (x * y))) * w913504)
  refine ⟨σ, fun x => ?_⟩
  haveI := w644189 p
  let ι : WittVector p (w080701.w702044 p) →+*
      AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))) :=
    (algebraMap (FractionRing (WittVector p (w080701.w702044 p)))
      (AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))))).comp
      (algebraMap (WittVector p (w080701.w702044 p)) (FractionRing (WittVector p (w080701.w702044 p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (w080701.w702044 p)))
      (AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (w080701.w702044 p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have w701094 : (Δ : AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p)))))
      with w524057
    have w646385 : fL ≠ 0 := (hT.monic.map _).ne_zero
    have w432456 : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots w646385, IsRoot, w524057, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := w360072 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [w360072, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact w432456 _ hτ
      · exact w432456 _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp w986570),
      Finset.card_univ, Fintype.card_fin, w524057, hT.monic.natDegree_map, hT.w351132] at hc
    omega
  choose Φ hΦ using hex
  have w723550 : Function.Injective Φ := fun τ τ' h =>
    w789972 hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨w723550, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have w167635 : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := w360072 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (w393044 co x)
    have e2 := w360072 ι (α (Φ τ)) (w393044 co x)
    have w694113 : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [w694113, e2, w627507 hT] at e1
    have w033666 : aeval (α (Φ τ)) (w393044 co x) = (Δ : WittVector p (w080701.w702044 p)) * σ (Φ τ) x := by
      simp only [σ, w999838]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (w080701.w702044 p)) u, w913504, one_mul]
    rw [w033666, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ w701094 e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (w080701.w702044 p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) w167635).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p)) := by
        rw [map_intCast, map_intCast]

end w439130
