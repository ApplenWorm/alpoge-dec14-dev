import P.M97374

set_option autoImplicit false
noncomputable section
namespace w872523.P.w397183
open w630365 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open w810138 (w613553)
open w810138.w645496 (w870640)

theorem w305434 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I w603599) :
    w293067 n (a * b) = w293067 n a * w293067 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype)

variable {K : w186652}

theorem v888293 (e : v864631 →+* ℂ) {k : w870640} (r : w409063 k →* v419327 K) (c : w409063 k →* w409063 k) (hr : v949032 e r)
    (hc : w357444 c) (s : w409063 k) (x : v864631) (hx : w974330 x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : v864631 →+* v864631))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem v821038 {A : w864268 K} {g : ℕ} (Φ : w196953 A g) (e : v864631 →+* ℂ) {k : w870640} (r : w409063 k →* v419327 K)
    (c : w409063 k →* w409063 k) (hr : v949032 e r) (hc : w357444 c) (n : ℕ+) (p : w613553 g → ZMod n)
    (hP : ∀ s : v419327 K, (∀ x, w974330 x → s x = x) → v089970 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : w409063 k) :
    w293067 n ((Φ.L.v663963 r).ρ (c s)) *ᵥ p = w293067 n ((Φ.L.v663963 r).ρ s) *ᵥ p := by
  have hu : ∀ x, w974330 x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, v888293 e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : w293067 n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.w560527 n).1 h)
  show w293067 n (Φ.L.ρ (r (c s))) *ᵥ p = w293067 n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, w305434, ← Matrix.mulVec_mulVec, h1]

def v780494 (K : w186652) : Over.mk (w756521 (algebraMap K v864631)) ⟶ Over.mk (w756521 (RingHom.id K)) :=
  Over.homMk (w756521 (algebraMap K v864631)) (by simp [w756521])

theorem w479460 {A : w864268 K} : Function.Injective fun P : A.v294081 (RingHom.id K) => v780494 K ≫ P := by
  intro P Q h
  haveI : Epi (w756521 (algebraMap K v864631)) := Flat.epi_of_flat_of_surjective _
  have h' : w756521 (algebraMap K v864631) ≫ P.left = w756521 (algebraMap K v864631) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem w157303 {A : w864268 K} (s : v419327 K) (P : A.v294081 (RingHom.id K)) : v089970 s (v780494 K ≫ P) = v780494 K ≫ P := by
  unfold v089970
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, v780494, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem w683170 {A : w864268 K} (P : A.v294081 (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (v780494 K ≫ P) := by
  obtain ⟨n, hn, w773064⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, w773064, MonObj.comp_one]⟩

end w872523.P.w397183

open w630365 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem w872523.P.w933038 : w872523.w613787 := by
  unfold w872523.w613787 w872523.v973332
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, w595136, hNX, hN⟩ := ht m
  have key : ∀ P : w872523.w207321 A, (∀ s : w872523.v419327 K, (∀ x, w872523.w974330 x → s x = x) → w872523.v089970 s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, w872523.w293067 n ((Φ.L.v663963 r).ρ (c s)) *ᵥ p = w872523.w293067 n ((Φ.L.v663963 r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.w560527 n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', w872523.P.w397183.v821038 Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : w872523.w207321 A | IsOfFinOrder P ∧ ∀ s : w872523.v419327 K, (∀ x, w872523.w974330 x → s x = x) → w872523.v089970 s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : w810138.w613553 g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, w143865⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, w961853⟩ := key P hfix n0 (by rw [w143865]; exact pow_orderOf_eq_one P)
    obtain ⟨w314287, w783849, w104612, h0⟩ := ht n0
    have hP0 : P ^ w314287 = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 w961853, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial w783849 w104612
    obtain ⟨p, hp, w573381⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p w573381) i
    simpa using this
  have w009678 : ((Fintype.piFinset fun _ : w810138.w613553 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : w810138.w613553 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (w810138.w613553 g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) w595136 using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : w872523.w207321 A | IsOfFinOrder P ∧ ∀ s : w872523.v419327 K, (∀ x, w872523.w974330 x → s x = x) → w872523.v089970 s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact w009678))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.v294081 (RingHom.id K) => w872523.P.w397183.v780494 K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => w872523.P.w397183.w479460 h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨w872523.P.w397183.w683170 P hP, fun s _ => w872523.P.w397183.w157303 s P⟩
