import Mathlib
import R.M03138
import R.M86799
import R.M86160
import R.M88175
import R.M73645
import R.M51147
import R.M97060
import R.M33473
import R.M26590
import R.M90830
import R.M29553
import R.M95754
import R.M18840
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w377297 {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | w425870
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne w425870, Ne.symm w425870]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem w594283 {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have w004750 : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have w260390 : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have w593734 : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, w004750]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [w260390 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have w540401 : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [w004750, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← w260390 t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have w362322 : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have w931535 : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, w931535]
      exact Ideal.mul_mem_left _ _ w540401
    · rw [← w260390 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (w593734 i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (w362322 i (Finset.mem_coe.mp hi))

theorem w792133 {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((w165449.v928173 k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let w467030 : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have w598010 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w080684 : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have w946005 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have w608883 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨w165449.v928173 k ι S', ?_⟩
  rw [← w165449.w257632 k ι S S' v]
  exact h

theorem w578586 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem w263727 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let w124511 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have w966318 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem w087172 {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [w049242, w259104 D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (w263727 hU hx)

private theorem w363769 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.w870747 ..

private theorem w481560 {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (w513829 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have w759487 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, w759487, Ideal.map_id]
  rw [← key J₁, w513829, key J₂]

theorem w483822 {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have w658532 : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have w593734 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.w513275 U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have w362322 : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.w513275 U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have w137697 : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine w481560 U' ?_
    rw [← w363769 U' e2, ← w362322, w593734, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [w137697, hs, Ideal.map_span]

def w732501 {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) (w501155 : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (w501155 i = none → w360251 (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, w501155 i = some j → w360251 (N[i]'hi) U = c.w230504 {j})

def w032451 {m : ℕ} (w501155 : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, w501155 i = some j → w501155 i' = some j → i = i'

theorem w017689 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : w059955 p (H :: N)) (w512847 : w537593 p Z N) (w523757 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m)
      (w501155 : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : w624375 p U m')
      (w271445 : Fin m') (w980239 : ℕ → Option (Fin m')),
      w360251 Z U = c.w230504 S ∧
      w360251 H U = c'.w230504 {w271445} ∧
      w732501 c w501155 N ∧
      w032451 w501155 N.length ∧
      w732501 c' (fun i => w980239 (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → w980239 (i + 1) ≠ some w271445) := by
  obtain ⟨U₁, w240482, m₁, c₁, a₁, S₁, w062385, w282632, w678689, w099722⟩ := w512847.w196662 hx
  have w525849 := ((w992416 p (H :: N)).mp hN).2 x
  obtain ⟨U₂, w301205, m₂, c₂, a₂, w058902, w762730, w712126⟩ := w525849.w196662
  obtain ⟨V, w440107, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨w240482, w301205⟩
  have w107286 : V ≤ U₁ := le_trans hVW inf_le_left
  have w222853 : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have w586018 : x ∈ H.support := Scheme.IdealSheafData.support_antitone w523757 hx
  obtain ⟨w271445, hj0⟩ : ∃ w271445 : Fin m₂, a₂ 0 = some w271445 := by
    cases w869464 : a₂ 0 with
    | none =>
        exfalso
        have h := w762730 0 hlen0 w869464
        simp only [List.getElem_cons_zero] at h
        exact w042609 H U₂ h x w301205 w586018
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, w440107, hxV, m₁, c₁.v243971 w107286, a₁, S₁, m₂, c₂.v243971 w222853, w271445, a₂,
    w575961 w107286 c₁ Z S₁ w099722, ?_, ?_, ?_, ?_, ?_⟩
  · have h := w712126 0 hlen0 w271445 hj0
    simp only [List.getElem_cons_zero] at h
    exact w575961 w222853 c₂ H {w271445} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact w723250 (N[i]'hi) w107286 (w282632 i hi hn)
    · exact w575961 w107286 c₁ (N[i]'hi) {j} (w678689 i hi j hs)
  · intro i i' hi hi' j h h'
    exact w062385 i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := w762730 (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact w723250 (N[i]'hi) w222853 h
    · have h := w712126 (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact w575961 w222853 c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have w579418 := w058902 (i + 1) hi' 0 hlen0 w271445 hcon hj0
    omega

private theorem w903338 {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨w109143, rfl⟩ ⟨w691979, rfl⟩
           refine ⟨fun i => w109143 i + w691979 i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨w109143, rfl⟩
           refine ⟨fun i => r * w109143 i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have w839087 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j w839087]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem w104540 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : w624375 p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : w360251 I U = c.w230504 {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.v724479 j} : Set Γ(X, U)) := by
  rw [c.w301477 hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem w178512 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : w624375 p U m)
    (w501155 : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : w624375 p U m')
    (w271445 : Fin m') (w980239 : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (w859824 : x ∈ Z.support)
    (w833458 : w732501 c w501155 N)
    (hZU : w360251 Z U = c.w230504 S)
    (w107961 : w360251 H U = c'.w230504 {w271445})
    (w178908 : w732501 c' (fun i => w980239 (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → w980239 (i + 1) ≠ some w271445)
    (w523757 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.v724479 w271445 = ∑ j ∈ S, a j * c.v724479 j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → w501155 i ≠ some j := by
  classical
  let w287629 : Algebra k Γ(X, U) := w574930 k p U
  let w076854 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have w127378 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.v648322
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.w808649 hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.v724479 w271445) = 1 ∧ ∀ t : Fin m', t ≠ w271445 → D (c'.v724479 t) = 0 := by
    refine ⟨w165449.w175951 k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up w271445), ?_, ?_⟩
    · rw [← c'.w603858 w271445]
      exact w165449.w486789 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up w271445)
    · intro t ht
      rw [← c'.w603858 t]
      exact w165449.w484034 k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up w271445) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have w692293 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) :=
    c.w301477 hU Z S hZU
  have w323015 : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    w644406 Z hU hx w859824
  have w860387 : ∀ j ∈ S, c.v724479 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine w323015 ?_
    rw [w692293]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have w252812 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.v724479 w271445} : Set Γ(X, U)) :=
    w104540 hU c' H w271445 w107961
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.v724479 w271445 = ∑ j ∈ S, a j * c.v724479 j := by
    refine w903338 c.v724479 S (c'.v724479 w271445) ?_
    rw [← w692293]
    refine w523757 ⟨U, hU⟩ ?_
    rw [w252812]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → w501155 i ≠ some j
  · exact hex
  · exfalso
    have w058356 : ∀ j ∈ S, ∀ i : ℕ, i < N.length → w501155 i = some j →
        D (c.v724479 j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j w839087 i hi hli
      obtain ⟨-, hsome⟩ := w833458 i hi
      have w931575 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.v724479 j} : Set Γ(X, U)) :=
        w104540 hU c (N[i]'hi) j (hsome j hli)
      have w729679 : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [w931575, Ideal.span_le, Set.singleton_subset_iff]
        exact w860387 j w839087
      obtain ⟨w743262, w885967⟩ := w178908 i hi
      cases hlv : w980239 (i + 1) with
      | none =>
          exact absurd (w087172 (N[i]'hi) hU hx w729679)
            (w042609 (N[i]'hi) U (w743262 hlv) x hx)
      | some t =>
          have w226117 : t ≠ w271445 := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have w562481 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.v724479 t} : Set Γ(X, U)) :=
            w104540 hU c' (N[i]'hi) t (w885967 t hlv)
          have hct : c'.v724479 t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine w729679 ?_
            rw [w562481]
            exact Ideal.subset_span rfl
          have hmem : c.v724479 j ∈ Ideal.span ({c'.v724479 t} : Set Γ(X, U)) := by
            rw [← w562481, w931575]
            exact Ideal.subset_span rfl
          obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.mp hmem
          have w675665 : D (c.v724479 j) = c'.v724479 t * D v := by
            rw [← w573381, Derivation.leibniz, hD0 t w226117, smul_zero, zero_add, smul_eq_mul]
          rw [w675665]
          exact Ideal.mul_mem_right _ _ hct
    have w313712 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.v724479 j) + c.v724479 j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.v724479 w271445) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.v724479 j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.v724479 j) := map_sum D (fun j => a j * c.v724479 j) S
          _ = ∑ j ∈ S, (a j * D (c.v724479 j) + c.v724479 j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ w501155 i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (w058356 j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra w716986
            exact hex ⟨j, hj, w716986, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (w860387 j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr w313712)

theorem w020707 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (w651975 : algebraMap k Γ(X, U) = w966520 k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.w501774)
    (j : Fin m) :
    w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.v724479 j) := by
  rw [w165449.w554027, w165449.w581783, hc,
    w624375.w162317]

theorem w460819 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = w966520 k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let w798136 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let w238239 : Algebra k Γ(X, V) := w574930 k p V
  have hk : (algebraMap k Γ(X, V)) = w966520 k p V :=
    w689981 k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have w127378 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := w412923 k p ⟨V, hV⟩ hk
  have w507352 : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have w190408 : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact w507352
  have w553300 : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ w798136 :=
    ⟨hf, w190408⟩
  exact w553300

theorem w467594 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : w624375 p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (w839087 : j ∈ S)
    (hS : ∀ i ∈ S, c.v724479 i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : w624375 p V m),
      (∀ i : Fin m, i ≠ j →
          c'.v724479 i = (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) ∧
      c'.v724479 j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.v724479 i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let w632765 : Algebra k Γ(X, U) := w574930 k p U
  let w928370 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have w201357 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.v648322
  have w880724 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.w808649 hU
  obtain ⟨v, w361038, w879684⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.v724479 i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.v724479 i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.v724479 i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.v724479 i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have w478383 : ∀ i : ULift.{u} (Fin m),
      w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.v724479 i.down) := fun i =>
    w020707 c (w689981 k p U)
      (w624375.w163235 c) i.down
  have w887369 : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.v724479 i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, w361038]
    · rw [Function.update_apply, if_neg hi, w879684 i hi, w478383 i]
  have w077856 : (w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.v724479 i) := by
    rw [w887369, w377297, w165449.w329764]
  have w000362 : w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.v724479 j) = 1 := by
    rw [← c.w603858 j]
    exact w165449.w486789 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have w564942 : ∀ i : Fin m, i ≠ j →
      w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.v724479 i) = 0 := by
    intro i hi
    rw [← c.w603858 i]
    exact w165449.w484034 k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have w498260 : w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.v724479 i) =
      a j + ∑ i ∈ S, c.v724479 i *
        w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.v724479 i) = 0 := by
      intro i _ hij
      rw [w564942 i hij, mul_zero]
    have h1 : w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.v724479 i) =
        (∑ i ∈ S, a i * w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.v724479 i)) +
          ∑ i ∈ S, c.v724479 i * w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j w839087 h3, w000362, mul_one]
  have w912086 : (w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [w077856]
    intro hmem
    refine haj ?_
    have hrw : a j =
        w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.v724479 i) -
          ∑ i ∈ S, c.v724479 i * w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [w498260]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, w799495⟩ : ∃ g : Γ(X, U), g =
      (w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have w220496 : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [w799495]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact w912086 h
    · exact haj h
  have w440107 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := w438598 hU hx g w220496
  let w483088 : Algebra k Γ(X, X.basicOpen g) := w574930 k p (X.basicOpen g)
  have w862198 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have w149208 : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    w691519 k p U g (w689981 k p U)
      (w689981 k p (X.basicOpen g)) rfl
  have w862316 : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← w799495]
  rw [hmul] at w862316
  have w264660 := isUnit_of_mul_isUnit_left w862316
  have w219423 := isUnit_of_mul_isUnit_right w862316
  obtain ⟨e, he⟩ := w792133 (Submonoid.powers g) v w264660
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have w681963 : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have w990265 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [w990265]
    exact he
  have w733590 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    w175508 k p (X.basicOpen g) w440107
      (w689981 k p (X.basicOpen g))
  have hFE := w165449.w646281 e w w681963
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = w966520 k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (w689981 k p (X.basicOpen g)) b)
  have w221785 : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have w468319 : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    w460819 p w440107
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := w290603 p w440107 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC w221785 w468319
  refine ⟨X.basicOpen g, w440107, hVU, hxV, c', ?_, ?_, w219423⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (w879684 (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) w361038)

theorem w965245 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : w059955 p (H :: N)) (w512847 : w537593 p Z N)
    (w523757 : H ≤ Z) : w537593 p Z (H :: N) := by
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, w501155, S, m', c', w271445, w980239, hZU, w107961, w833458, w932365, w178908, hj0⟩ :=
    w017689 p Z H N hN w512847 w523757 x hx
  obtain ⟨a, ha, j, w839087, w716986, w238309⟩ :=
    w178512 p hU hxU c w501155 S c' w271445 w980239 Z H N hx w833458 hZU w107961 w178908 hj0 w523757
  have w692293 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) :=
    c.w301477 hU Z S hZU
  have w252812 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.v724479 w271445} : Set Γ(X, U)) :=
    w104540 hU c' H w271445 w107961
  have w860387 : ∀ i ∈ S, c.v724479 i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine w644406 Z hU hxU hx ?_
    rw [w692293]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, w882851, w740168, w335385⟩ :=
    w467594 p hU c hxU S a j w839087 w860387 w716986
  have w344795 : c2.v724479 = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, w740168, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact w882851 i hij
  have w500772 : Ideal.span (c2.v724479 '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) ''
        (S : Set (Fin m))) := by
    rw [w344795]
    exact w594283
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j w839087 w335385
  have w415509 : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.v724479 '' (S : Set (Fin m))) := by
    rw [w500772, w483822 Z hU hV hVU (c.v724479 '' (S : Set (Fin m))) w692293,
      Set.image_image]
  have w848224 : w360251 Z V = c2.w230504 S :=
    w171447 hV c2 Z S w415509
  have w739213 : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.v724479 '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      w483822 H hU hV hVU ({c'.v724479 w271445} : Set Γ(X, U)) w252812,
      Set.image_singleton, ha, ← w740168]
  have w429831 : w360251 H V = c2.w230504 {j} :=
    w171447 hV c2 H {j} w739213
  have w483255 : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), w501155 i = some t →
      w360251 (N[i]'hi) V = c2.w230504 {t} := by
    intro i hi t hlt
    have w271128 : t ≠ j := by
      intro hcon
      exact w238309 i hi (by rw [hlt, hcon])
    have w382373 : w360251 (N[i]'hi) U = c.w230504 {t} := (w833458 i hi).2 t hlt
    have w547959 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.v724479 t} : Set Γ(X, U)) :=
      w104540 hU c (N[i]'hi) t w382373
    have w628565 : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.v724479 '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, w882851 t w271128,
        w483822 (N[i]'hi) hU hV hVU ({c.v724479 t} : Set Γ(X, U)) w547959,
        Set.image_singleton]
    exact w171447 hV c2 (N[i]'hi) {t} w628565
  have w222288 : ∀ (i : ℕ) (hi : i < N.length), w501155 i = none →
      w360251 (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact w723250 (N[i]'hi) hVU ((w833458 i hi).1 hn)
  obtain ⟨w804250, w993088, w282488⟩ :
      ∃ w110838 : ℕ → Option (Fin m), w110838 0 = some j ∧ ∀ i : ℕ, w110838 (i + 1) = w501155 i :=
    ⟨fun i => if i = 0 then some j else w501155 (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, w804250, S, ?_, ?_, ?_, w848224⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | w674330
    · rcases i' with _ | w315631
      · rfl
      · exfalso
        rw [w993088] at h1
        rw [w282488 w315631] at h2
        have hb : w315631 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact w238309 w315631 hb (h2.trans h1.symm)
    · rcases i' with _ | w315631
      · exfalso
        rw [w993088] at h2
        rw [w282488 w674330] at h1
        have hb : w674330 < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact w238309 w674330 hb (h1.trans h2.symm)
      · rw [w282488 w674330] at h1
        rw [w282488 w315631] at h2
        have hb1 : w674330 < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : w315631 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := w932365 w674330 w315631 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | w674330
    · rw [w993088] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [w282488 w674330] at hn
      have hb : w674330 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact w222288 w674330 hb hn
  · intro i hi t hs
    rcases i with _ | w674330
    · rw [w993088] at hs
      have w271128 : t = j := (Option.some.inj hs).symm
      subst w271128
      exact w429831
    · rw [w282488 w674330] at hs
      have hb : w674330 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact w483255 w674330 hb t hs

end w947660
