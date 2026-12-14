module
public import P.M02302
import P.M74472

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.Core (v827334)
open w439130.w966260.v542217 (w007973)
open w357961.w080701 (w702044)

section w206673
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem w629416 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (w021680 c x) = w021680 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [w021680]
  · intro i; cases i <;> simp [w021680]

private theorem w377777 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (w021680 c x f) = w021680 (φ ∘ c) (φ ∘ x) f := by
  rw [← w629416]; rfl

private theorem w417466 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (w930919 c x Θ a) = w930919 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [w930919, Polynomial.hom_eval₂, w629416]

private theorem w807605 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : w094771 I c) : w094771 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem w232533 {Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : v621234.w884527 𝓜 c T Θ v) :
    v621234.w884527 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← w377777]; exact h1.map φ, by rw [← w417466, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← w377777, ← w417466, ← map_mul, h3 f]

end w206673

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem w757447 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem w664148 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem w234243 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, w757447]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, w664148, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem w938952 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (w234243 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem w958362 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem w890927 {A : Type} [CommRing A] [Nontrivial A] (f : w702044 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section w233111
variable {C : Type} [CommRing C] (g : Polynomial C)

private def w469312 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem w797096 (a : C) :
    w469312 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem w668749 (hg : g.Monic) : Function.Injective (w469312 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : w469312 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [w469312, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem w340986 {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end w233111

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : v827334 γ s Φ B) (c : γ → WittVector p (w702044 p))

private abbrev w482132 (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (w702044 p)

private def w246098 : γ → w482132 p s η := fun g => C ((c g).coeff 0)

private def w589787 (p s : ℕ) [Fact p.Prime] : Fin s → w482132 p s η :=
  fun i => X (Sum.inl i, 0)

private def w483732 : w482132 p s η :=
  w021680 (w246098 η (s := s) c) (w589787 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev w509568 : Type := Localization.Away (w483732 η 𝓜 c)

private def w641308 : Polynomial (w509568 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (w482132 p s η) (w509568 η 𝓜 c)).comp
    (w021680 (w246098 η c) (w589787 η p s)))

private abbrev w024410 : Type := AdjoinRoot (w641308 η 𝓜 c)

private def w561416 : w482132 p s η →+* w024410 η 𝓜 c :=
  (AdjoinRoot.of (w641308 η 𝓜 c)).comp (algebraMap (w482132 p s η) (w509568 η 𝓜 c))

private def w328019 : γ → WittVector p (w024410 η 𝓜 c) :=
  fun g => WittVector.map ((w561416 η 𝓜 c).comp C) (c g)

private def w543462 : Fin s → WittVector p (w024410 η 𝓜 c) :=
  fun i => WittVector.mk p fun j => w561416 η 𝓜 c (X (Sum.inl i, j))

private theorem w065993 {S : Type} [CommRing S] (μ : w509568 η 𝓜 c →+* S) (x : S) :
    (w641308 η 𝓜 c).eval₂ μ x =
      w930919 ((μ.comp (algebraMap (w482132 p s η) (w509568 η 𝓜 c))) ∘ w246098 η c)
        ((μ.comp (algebraMap (w482132 p s η) (w509568 η 𝓜 c))) ∘ w589787 η p s) x 𝓜.W := by
  unfold w641308 w930919
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, w629416]

private theorem w157848 :
    w930919 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s)
      (AdjoinRoot.root (w641308 η 𝓜 c)) 𝓜.W = 0 := by
  have := w065993 η 𝓜 c (AdjoinRoot.of (w641308 η 𝓜 c))
    (AdjoinRoot.root (w641308 η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem w311016 : IsUnit (w561416 η 𝓜 c (w483732 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (w483732 η 𝓜 c)).map (AdjoinRoot.of _)

private theorem w787962 :
    IsUnit (w561416 η 𝓜 c (w021680 (w246098 η (s := s) c) (w589787 η p s) 𝓜.dl)) := by
  have h : IsUnit (w561416 η 𝓜 c (w021680 (w246098 η (s := s) c) (w589787 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := w311016 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem w279782 (j : η) : IsUnit (w561416 η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (w561416 η 𝓜 c (w021680 (w246098 η (s := s) c) (w589787 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := w311016 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem w294433 {I : Ideal (MvPolynomial γ ℤ)} (hc : w094771 I c) :
    w094771 I (w561416 η 𝓜 c ∘ w246098 η (s := s) c) :=
  w807605 ((w561416 η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem w374980 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) :
    IsUnit (w930919 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s)
      (AdjoinRoot.root (w641308 η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (w021680 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s) 𝓜.dl) := by
    rw [← w377777]; exact w787962 η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * w930919 (w561416 η 𝓜 c ∘ w246098 η c)
    (w561416 η 𝓜 c ∘ w589787 η p s) (AdjoinRoot.root _) (𝓜.el f)) (w294433 η 𝓜 c hc) hd
    (w157848 η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem w924174 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) : (w641308 η 𝓜 c).Separable := by
  have h := w374980 η 𝓜 c hM hc
  have e : w930919 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s)
      (AdjoinRoot.root (w641308 η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (w641308 η 𝓜 c)) := by
    have hd : Polynomial.derivative (w641308 η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (w482132 p s η) (w509568 η 𝓜 c)).comp
          (w021680 (w246098 η c) (w589787 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, w629416]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (w641308 η 𝓜 c))
  have h1 : AdjoinRoot.mk (w641308 η 𝓜 c) (Polynomial.derivative (w641308 η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem w113608 :
    WittVector.constantCoeff ∘ w328019 η 𝓜 c = w561416 η 𝓜 c ∘ w246098 η c := by
  funext g; simp [w328019, w246098, WittVector.map_coeff]

private theorem w705845 :
    WittVector.constantCoeff ∘ w543462 η 𝓜 c = w561416 η 𝓜 c ∘ w589787 η p s := by
  funext i; simp [w543462, w589787]

private theorem w449601 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) [Nontrivial (w024410 η 𝓜 c)] :
    ∃ (Θ : WittVector p (w024410 η 𝓜 c)) (v : Φ → WittVector p (w024410 η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (w641308 η 𝓜 c) ∧
      v621234.w884527 𝓜 (w328019 η 𝓜 c) (w543462 η 𝓜 c) Θ v := by
  have : CharP (w024410 η 𝓜 c) p := w890927 ((w561416 η 𝓜 c).comp C)
  have w432456 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (w024410 η 𝓜 c)),
      (w930919 (w328019 η 𝓜 c) (w543462 η 𝓜 c) θ a).coeff 0 =
        w930919 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s) (θ.coeff 0) a := by
    intro a θ
    have := w417466 WittVector.constantCoeff (w328019 η 𝓜 c) (w543462 η 𝓜 c) θ a
    rw [w113608, w705845] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (w021680 (w328019 η 𝓜 c) (w543462 η 𝓜 c) f).coeff 0 =
        w021680 (w561416 η 𝓜 c ∘ w246098 η c) (w561416 η 𝓜 c ∘ w589787 η p s) f := by
    intro f
    have := w377777 WittVector.constantCoeff (w328019 η 𝓜 c) (w543462 η 𝓜 c) f
    rw [w113608, w705845] at this
    exact this
  obtain ⟨Θ, hΘ, w423507⟩ := v621234.w567295.w364708 p (w024410 η 𝓜 c) 1
    (𝓜.W.map (w021680 (w328019 η 𝓜 c) (w543462 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (w641308 η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := w432456 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (w641308 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, w157848] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := w432456 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (w641308 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (w374980 η 𝓜 c hM hc))
  have hdl : IsUnit (w021680 (w328019 η 𝓜 c) (w543462 η 𝓜 c) 𝓜.dl) := by
    apply w958362
    rw [hat, ← w377777]
    exact w787962 η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * w930919 (w328019 η 𝓜 c) (w543462 η 𝓜 c) Θ (𝓜.el f),
    (w423507 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem w569932 [Nontrivial (w024410 η 𝓜 c)] :
    ∃ u : η → (WittVector p (w024410 η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (w024410 η 𝓜 c)).coeff k = w561416 η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (w024410 η 𝓜 c) p := w890927 ((w561416 η 𝓜 c).comp C)
  refine ⟨fun j => (w958362
    (x := WittVector.mk p fun k => w561416 η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact w279782 η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem w888505 {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (w702044 p) S'] {dep : ι → ℕ}
    (f : w702044 p →+* S) (φ : S →+* S') (hf : algebraMap (w702044 p) S' = φ.comp f) (z : w300491 p ι S)
    (Q : v129527 (w702044 p) dep) :
    ev (w702044 p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem w778519 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : w300491 p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section w597018
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : v827334 γ s Φ Unit) (c : γ → WittVector p (w702044 p))

private theorem w073855 {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I)
    (hc : w094771 I c) {z : w024410 η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : w024410 η 𝓜 c →+* F),
      Function.Injective (ψ.comp (w561416 η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : w483732 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (w509568 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (w483732 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have w754179 : (1 : w024410 η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (w641308 η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (w641308 η 𝓜 c)), Subsingleton.elim (1 : w509568 η 𝓜 c) 0]
    rw [← mul_one z, w754179, mul_zero]
  have : IsDomain (w509568 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := w668749 (w641308 η 𝓜 c) (𝓜.monic.1.map _)
  have w418967 := w340986
    (h := (w641308 η 𝓜 c).map (algebraMap _ (FractionRing (w509568 η 𝓜 c))))
    (w924174 η 𝓜 c hM hc).map
  have hz' : w469312 (w641308 η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, w500641⟩ : ∃ Q : Ideal (AdjoinRoot ((w641308 η 𝓜 c).map
      (algebraMap _ (FractionRing (w509568 η 𝓜 c))))), Q.IsPrime ∧
        w469312 (w641308 η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : w469312 (w641308 η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (w418967.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((w641308 η 𝓜 c).map (algebraMap _ (FractionRing (w509568 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (w469312 (w641308 η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (w469312 (w641308 η 𝓜 c))).comp (w561416 η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (w509568 η 𝓜 c) (FractionRing (w509568 η 𝓜 c))
          (algebraMap (w482132 p s η) (w509568 η 𝓜 c) a)) := fun a => by
      simp only [w561416, RingHom.comp_apply]
      exact congrArg κ (w797096 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (w483732 η 𝓜 c)) (w509568 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (w509568 η 𝓜 c) (FractionRing (w509568 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply w500641
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem w985090 {n : ℕ} (P : w007973 (w702044 p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (w702044 p) Ω] T Θ (v : w300491 p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), w281707 𝓜 p c T Θ v →
      Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T) →
      ev (w702044 p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {w402835 : WittVector p (w024410 η 𝓜 c)} {w938855 : Φ → WittVector p (w024410 η 𝓜 c)}
    (hU : v621234.w884527 𝓜 (w328019 η 𝓜 c) (w543462 η 𝓜 c) w402835 w938855)
    (w425992 : η → (WittVector p (w024410 η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : w024410 η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (w561416 η 𝓜 c))) :
    ψ (eval₂ ((w561416 η 𝓜 c).comp C) (fun w => (Sum.elim w938855 (Sum.elim
      (fun j => (w425992 j : WittVector p _)) fun j => ((w425992 j)⁻¹ : (WittVector p (w024410 η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (w702044 p) F := (ψ.comp ((w561416 η 𝓜 c).comp C)).toAlgebra
  let emb : v973332 (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have w246726 : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have w000881 : ∀ Q' : w007973 (w702044 p) n (Fin s),
      ev (w702044 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (w543462 η 𝓜 c i)) Q' =
        ψ (w561416 η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [w888505 ((w561416 η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((w561416 η 𝓜 c).comp C) (fun w => (w543462 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((w561416 η 𝓜 c).comp C) ((w561416 η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((w561416 η 𝓜 c).comp C) (w561416 η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = w561416 η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = w561416 η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (w702044 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (w543462 η 𝓜 c i))) := by
    intro a b h
    rw [w000881, w000881] at h
    exact rename_injective emb w246726 (hψ h)
  have w167635 := w232533 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ w328019 η 𝓜 c =
      fun g => WittVector.map (algebraMap (w702044 p) F) (c g) := by
    funext g; ext j; simp [w328019, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at w167635
  have h0 := hgen F (fun i => WittVector.map ψ (w543462 η 𝓜 c i)) (WittVector.map ψ w402835)
    (fun f => WittVector.map ψ (w938855 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (w425992 j)) w167635 hinj
  rw [← w778519, w888505 ((w561416 η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end w597018

theorem w382300 : w877773 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u w167635
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := w890927 (algebraMap (w702044 p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
  have w575759 : v621234.w884527 𝓜 cS T Θ v := w167635
  let β₀ : w482132 p s η →+* S := eval₂Hom (algebraMap (w702044 p) S) fun w842588 =>
    (Sum.elim T (fun j => (u j : WittVector p S)) w842588.1).coeff w842588.2
  have w746267 : β₀ ∘ w246098 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, w246098, cS, WittVector.map_coeff]
  have w971392 : β₀ ∘ w589787 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, w589787]
  have w675720 : IsUnit (β₀ (w483732 η 𝓜 c)) := by
    change IsUnit (β₀ (w021680 (w246098 η (s := s) c) (w589787 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, w377777, w746267, w971392, ← w377777, map_prod]
    refine (w575759.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : w509568 η 𝓜 c →+* S := IsLocalization.Away.lift (w483732 η 𝓜 c) w675720
  have hμ : μ.comp (algebraMap (w482132 p s η) (w509568 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ w675720
  have w432456 : (w641308 η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [w065993, hμ, w746267, w971392]
    have := w417466 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [w575759.2.1, map_zero] at this
    exact this.symm
  let φ : w024410 η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) w432456
  have hφ : ∀ a, φ (w561416 η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, w561416, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (w024410 η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨w402835, w938855, w423507, hU⟩ := w449601 η 𝓜 c hM hc
  obtain ⟨w425992, w459517⟩ := w569932 η 𝓜 c
  have hP : WittVector.map φ ∘ w328019 η 𝓜 c = cS := by
    funext g; ext j; simp [w328019, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ w543462 η 𝓜 c = T := by
    funext i; ext j; simp [w543462, WittVector.map_coeff, hφ, β₀]
  have hS' := w232533 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ w402835 = Θ := by
    refine w938952 (𝓜.W.map (w021680 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact w575759.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, w423507, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have w234599 : w094771 I cS := w807605 (WittVector.map (algebraMap (w702044 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v w234599 w575759.1 w575759.2.1 w575759.2.2).1).map
        WittVector.constantCoeff
  have w573381 : (fun f => WittVector.map φ (w938855 f)) = v := by
    funext f
    apply w575759.1.mul_left_cancel
    rw [w575759.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (w425992 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, w459517, hφ, β₀]
  have hf : algebraMap (w702044 p) S = φ.comp ((w561416 η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : w300491 p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim w938855 (Sum.elim (fun j => (w425992 j : WittVector p _))
        fun j => ((w425992 j)⁻¹ : (WittVector p (w024410 η 𝓜 c))ˣ)) l) := by
    rw [w778519, w573381]
    simp only [hu]
  rw [e, w888505 ((w561416 η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, w095202⟩ := w073855 η 𝓜 c hM hc hz
  exact w095202 (w985090 η 𝓜 c P hgen hU w425992 ψ hψ)

end w439130.V.v817492
