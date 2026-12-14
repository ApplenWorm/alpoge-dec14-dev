import P.M22050
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.M60306

section

noncomputable section
namespace w403962.w820376.w057328.w384654
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w080701 (w702044)

section w206673
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem w629416 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (w002467 c x) = w002467 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [w002467]
  · intro i; cases i <;> simp [w002467]

theorem w377777 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (w002467 c x f) = w002467 (φ ∘ c) (φ ∘ x) f := by
  rw [← w629416]; rfl

theorem w417466 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (w678977 c x Θ a) = w678977 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [w678977, Polynomial.hom_eval₂, w629416]

theorem w807605 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : w215010 I c) : w215010 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem w232533 {Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : w957938.w320435 𝓜 c T Θ v) :
    w957938.w320435 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← w377777]; exact h1.map φ, by rw [← w417466, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← w377777, ← w417466, ← map_mul, h3 f]

end w206673

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem w757447 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem w664148 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem w234243 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

theorem w938952 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

theorem w958362 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem w150676 {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : w759676.w931022 n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem w494380 {n : ℕ} {a b : WittVector p R} (h : w759676.w931022 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def w117076 (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def w749530 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (w117076 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (w117076 q).get i * Polynomial.C (Ring.inverse ((w117076 q).get i).leadingCoeff)

def w810337 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (w117076 q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, w749530 q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem w031838 (i : Fin (w117076 q).length) : (w117076 q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem w037451 (i : Fin (w117076 q).length) :
    Irreducible ((w117076 q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem w428668 (hq : q.Monic) (i : Fin (w117076 q).length) :
    IsUnit ((w117076 q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := w031838 i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem w342696 (hq : q.Monic) (i : Fin (w117076 q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((w117076 q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (w428668 hq i).unit ▸
    (w428668 hq i).unit⁻¹.isUnit)

theorem w657295 (hq : q.Monic) (i : Fin (w117076 q).length) :
    (w749530 q i).Monic := by
  have hu := w428668 hq i
  unfold w749530 Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem w973837 (hq : q.Monic) (i : Fin (w117076 q).length) :
    Irreducible (w749530 q i) :=
  (associated_mul_unit_right ((w117076 q).get i) _ (w342696 hq i)).irreducible_iff.mp
    (w037451 i)

theorem w665856 (hq : q.Monic) : ∏ i, w749530 q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => w657295 hq i) hq ?_
  have h1 : Associated (∏ i, w749530 q i) (∏ i, (w117076 q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (w342696 hq i)
  have h2 : ∏ i, (w117076 q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, w117076, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem w638160 (hq : q.Monic) (i : Fin (w117076 q).length) :
    w749530 q i * w810337 q i = q := by
  rw [w810337, Finset.mul_prod_erase _ _ (Finset.mem_univ i), w665856 hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem w302445 {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem w287628 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (w002467
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : w002467 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [w002467, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact w302445 _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem w144276 {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem w325627 {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem w177326 {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have w266882 : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have w713276 : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ w713276
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, w266882] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, w266882]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section w090445
variable (k : Type) [Field k] (s n : ℕ)

abbrev w084030 : Type := v129527 k fun _ : Fin s => n

abbrev w856303 : Type := FractionRing (w084030 k s n)

def w614688 (hn : 0 < n) (l : Fin s) : v973332 fun _ : Fin s => n := ⟨(l, 0), hn⟩

def v545052 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] w084030 k s n :=
  rename (w614688 s n hn)

def w955298 : w084030 k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : v973332 (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem w281563 (hn : 0 < n) :
    (w955298 k s n).toRingHom.comp (v545052 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (w955298 k s n).comp (v545052 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, v545052, rename_X, w955298, aeval_X]
      simp [w614688]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem w793371 (hn : 0 < n) : Function.Injective (v545052 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [w614688] using congrArg (fun v : v973332 (fun _ : Fin s => n) => v.1.1) h

def w526226 (hn : 0 < n) : MvPolynomial (Fin s) k →+* w856303 k s n :=
  (algebraMap (w084030 k s n) (w856303 k s n)).comp (v545052 k s n hn).toRingHom

def w381131 (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (w117076 q).length) : Polynomial (w856303 k s n) :=
  (w749530 q i).map (w526226 k s n hn)

theorem w312534 {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (w117076 q).length) : Irreducible (w381131 k s n q hn i) := by
  rw [w381131, w526226, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((w657295 hq i).map _)).mp
    (w177326 _ _ (w281563 k s n hn) (w657295 hq i)
      (w973837 hq i))

end w090445

section w112445
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ Unit)
  (c : γ → WittVector p (w702044 p))

def w280736 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (w702044 p) :=
  w002467 (fun g => C ((c g).coeff 0)) X

def w483732 : MvPolynomial (Fin s) (w702044 p) := w280736 (s := s) c 𝓜.dl

def w197318 : Polynomial (MvPolynomial (Fin s) (w702044 p)) := 𝓜.W.map (w280736 c)

theorem w992002 : (w197318 𝓜 c).Monic := 𝓜.monic.1.map _

theorem v107255 {S : Type} [CommRing S] [Algebra (w702044 p) S]
    (ψ : MvPolynomial (Fin s) (w702044 p) →ₐ[w702044 p] S) :
    (ψ : MvPolynomial (Fin s) (w702044 p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (w702044 p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem w932439 {S : Type} [CommRing S] [Algebra (w702044 p) S]
    (ψ : MvPolynomial (Fin s) (w702044 p) →ₐ[w702044 p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w002467 (fun g => algebraMap (w702044 p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (w280736 c f) := by
  have h := w377777 (ψ : MvPolynomial (Fin s) (w702044 p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [v107255] at h
  rw [w280736]
  exact h.symm

theorem w152918 {S : Type} [CommRing S] [Algebra (w702044 p) S]
    (ψ : MvPolynomial (Fin s) (w702044 p) →ₐ[w702044 p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w678977 (fun g => algebraMap (w702044 p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (w280736 c)).map (ψ : MvPolynomial (Fin s) (w702044 p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, w678977, w280736, w629416,
      v107255]
  rfl

abbrev w207823 (S : Type) [CommRing S] [Algebra (w702044 p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (w702044 p) S) (c g)

theorem w705526 (S : Type) [CommRing S] [Algebra (w702044 p) S] :
    WittVector.constantCoeff ∘ w207823 c S = fun g => algebraMap (w702044 p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def w679184 {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S) :
    MvPolynomial (Fin s) (w702044 p) →ₐ[w702044 p] S :=
  aeval fun l => (T l).coeff 0

theorem w029034 {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (w002467 (w207823 c S) T f).coeff 0 = w679184 T (w280736 c f) := by
  have h := w377777 WittVector.constantCoeff (w207823 c S) T f
  rw [w705526] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => w679184 T (X l) := by
    funext l; simp [w679184]
  rw [← WittVector.constantCoeff_apply, h, hx, w932439]

theorem w771447 {S : Type} [CommRing S] [Algebra (w702044 p) S]
    (T : w300491 p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (w678977 (w207823 c S) T θ a).coeff 0 =
      ((a.map (w280736 c)).map (w679184 T : MvPolynomial (Fin s) (w702044 p) →+* S)).eval
        (θ.coeff 0) := by
  have h := w417466 WittVector.constantCoeff (w207823 c S) T θ a
  rw [w705526] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => w679184 T (X l) := by
    funext l; simp [w679184]
  rw [← WittVector.constantCoeff_apply, h, hx, w152918, WittVector.constantCoeff_apply]

variable {c}

theorem w368710 {I : Ideal (MvPolynomial γ ℤ)} (hM : w472808 𝓜 I)
    (hc : w215010 I c) {F : Type} [Field F] [Algebra (w702044 p) F] (T : w300491 p (Fin s) F) (r :
        F)
    (hd : w679184 T (w483732 𝓜 c) ≠ 0)
    (hr : ((w197318 𝓜 c).map (w679184 T : MvPolynomial (Fin s) (w702044 p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : w300491 p Φ F), Θ.coeff 0 = r ∧ w281707 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (w702044 p) F).injective p
  have w577065 : w215010 I (fun g => algebraMap (w702044 p) F ((c g).coeff 0)) :=
    w807605 ((algebraMap (w702044 p) F).comp WittVector.constantCoeff) hc
  have w487927 : IsUnit (w002467 (fun g => algebraMap (w702044 p) F ((c g).coeff 0))
      (fun l => w679184 T (X l)) 𝓜.dl) := by
    rw [w932439]; exact hd.isUnit
  have w547309 : w678977
      (fun g => algebraMap (w702044 p) F ((c g).coeff 0)) (fun l => w679184 T (X l)) r
      𝓜.W = 0 := by
    rw [w152918]; exact hr
  have w197245 := (hM F _ _ r (fun f => ↑w487927.unit⁻¹ * w678977 (fun g => algebraMap (w702044 p) F
    ((c g).coeff 0)) (fun l => w679184 T (X l)) r (𝓜.el f)) w577065 w487927 w547309
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [w152918] at w197245
  obtain ⟨Θ, hΘ, w423507⟩ := w957938.w799978 p F 1 (𝓜.W.map (w002467
      (w207823 c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (w678977 (w207823 c F) T _ 𝓜.W).coeff 0 = 0
      rw [w771447, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((w678977 (w207823 c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [w771447, WittVector.teichmuller_coeff_zero]
      exact w197245)
  have hdl : IsUnit (w002467 (w207823 c F) T 𝓜.dl) :=
    w958362 (by rw [w029034]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * w678977 (w207823 c F) T Θ (𝓜.el f),
    (w423507 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def w608097 {F : Type} [CommRing F] (n : ℕ) (T : w300491 p (Fin s) F) : w300491 p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem w836453 {I : Ideal (MvPolynomial γ ℤ)} (hM : w472808 𝓜 I)
    (hc : w215010 I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (w702044 p) F]
    {T : w300491 p (Fin s) F} {Θ : WittVector p F} {v : w300491 p Φ F} (h : w281707 𝓜 p c T Θ v) :
    ∃ (w223361 : WittVector p F) (v' : w300491 p Φ F), w281707 𝓜 p c (w608097 n T) w223361 v' ∧
      w223361.coeff 0 = Θ.coeff 0 ∧ ∀ f, w759676.w931022 n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (w702044 p) F).injective p
  obtain ⟨hdl, hW, w298783⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ w608097 n T = tr ∘ T := funext fun l =>
    w494380 fun j hj => by simp [w608097, hj]
  have w577065 : w215010 I (w207823 c F) :=
    w807605 (WittVector.map (algebraMap (w702044 p) F)) hc
  have w432456 : ∀ θ a, tr (w678977 (w207823 c F) (w608097 n T) θ a) =
      tr (w678977 (w207823 c F) T θ a) := fun θ a => by
    rw [w417466, w417466, hT]
  have hat : ∀ f, tr (w002467 (w207823 c F) (w608097 n T) f) =
      tr (w002467 (w207823 c F) T f) := fun f => by
    rw [w377777, w377777, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    w150676 h 0 hn
  have w197245 := (hM _ (w207823 c F) T Θ v w577065 hdl hW w298783).1
  obtain ⟨w223361, w755122, w684310⟩ := w957938.w799978 p F n
    (𝓜.W.map (w002467 (w207823 c F) (w608097 n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply w150676
      change tr (w678977 (w207823 c F) (w608097 n T) Θ 𝓜.W) = tr 0
      rw [w432456, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((w678977 (w207823 c F) (w608097 n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (w432456 Θ _)]
      exact w197245.map WittVector.constantCoeff)
  have w703458 : IsUnit (w002467 (w207823 c F) (w608097 n T) 𝓜.dl) :=
    w958362 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have w171839 : tr w223361 = tr Θ := w494380 w684310
  refine ⟨w223361,
      fun f => ↑w703458.unit⁻¹ * w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f),
    ⟨w703458, by rw [Polynomial.eval_map] at w755122; exact w755122,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, w684310 0 hn, fun f => ?_⟩
  apply w150676
  apply (hdl.map tr).mul_left_cancel
  have e1 : w002467 (w207823 c F) (w608097 n T) 𝓜.dl * (↑w703458.unit⁻¹ *
      w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f)) =
        w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f)) =
      tr (w678977 (w207823 c F) T Θ (𝓜.el f)) := by
    rw [w417466, w417466, hT, w171839]
  calc tr (w002467 (w207823 c F) T 𝓜.dl) * tr (↑w703458.unit⁻¹ *
        w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f)) =
        tr (w002467 (w207823 c F) (w608097 n T) 𝓜.dl * (↑w703458.unit⁻¹ *
          w678977 (w207823 c F) (w608097 n T) w223361 (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (w678977 (w207823 c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (w002467 (w207823 c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, w298783 f]

end w112445

end w403962.w820376.w057328.w384654
