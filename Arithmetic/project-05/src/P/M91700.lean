module
public import P.M62209
public import P.M39885
public import P.M35996
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w789338

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def v454453 (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem w482652 {H : MvPolynomial σ ℤ} (hH : v992012 e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), v454453 v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [v454453]⟩

private theorem w775949 {H : MvPolynomial σ ℤ} (hH : v992012 e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem w467161 {H H' : MvPolynomial σ ℤ} (hH : v992012 e H) (w837062 : v992012 e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (v454453 v) = H'.coeff (v454453 v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := w482652 hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := w482652 w837062 ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem w846641 {H : MvPolynomial σ ℤ} (hH : v992012 e H) (v : σ → Fin (e + 1)) :
    H.coeff (v454453 v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := w775949 hH (v454453 v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem w998951 (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (v454453 v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => w846641 hH v) (fun H hH H' w837062 h => w467161 hH w837062 (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem w979340 :
    (w998951 σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (w998951 σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (v454453 v)) (fun H hH => ?_)
          (fun H hH H' w837062 h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => w846641 ((Set.Finite.mem_toFinset (w998951 σ e)).1 hH) v
        · exact w467161 ((Set.Finite.mem_toFinset (w998951 σ e)).1 hH)
            ((Set.Finite.mem_toFinset (w998951 σ e)).1 w837062) (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w104209 {S S' σ F : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S']
    [FunLike F S S'] [RingHomClass F S S'] (φ : F) (x : σ → S) (H : MvPolynomial σ ℤ) :
    φ (aeval x H) = aeval (fun i => φ (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {E : Type} [Field E] {r : ℕ} (T : Finset (Fin (r + 1)))

private theorem w524241 (H : MvPolynomial (Option T) ℤ) :
    (w343288.w165129 (E := E) T H).natDegree ≤ H.totalDegree := by
  have : (aeval (fun o : Option T => o.elim Polynomial.X fun t =>
      Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) :
        MvPolynomial (Option T) ℤ →ₐ[ℤ] Polynomial (FractionRing (MvPolynomial T E))).toRingHom =
      (Polynomial.mapRingHom (aeval fun t : T =>
        algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t) :
          MvPolynomial T ℤ →ₐ[ℤ] FractionRing (MvPolynomial T E)).toRingHom).comp
        (optionEquivLeft ℤ T).toAlgHom.toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  rw [w343288.w165129]
  refine (congrArg Polynomial.natDegree (RingHom.congr_fun this H)).trans_le ?_
  exact Polynomial.natDegree_map_le.trans
    ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem v708517 {Γ : ℕ → ℕ} (hΓ : w767388 Γ) (g : ℕ) :
    2 ^ g * (((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g * g ^ g) ≤ Γ^[6] g := by
  have h0 : g ≤ Γ^[0] g := le_rfl
  have hc : 2 * 2 ^ g + 1 ≤ Γ^[1] g := by
    have h1 : (g + 2) ^ (g + 2) ≤ Γ g := hΓ.2 g
    have h2 : 2 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (g + 2) = 4 * 2 ^ g := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ g := by positivity
    show _ ≤ Γ g
    omega
  have hg1 : g + 1 ≤ Γ^[1] g := by
    have := hΓ.w188650 g
    show _ ≤ Γ g
    omega
  have he : (g + 1) ^ (g + 1) ≤ Γ^[2] g := hΓ.v049081 hg1 hg1
  have hN : (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) ≤ Γ^[3] g := hΓ.v049081 (hΓ.up hc (by norm_num)) he
  have w762611 : ((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g ≤ Γ^[4] g := hΓ.v049081 hN (hΓ.up h0 (by norm_num))
  have hgg : g ^ g ≤ Γ^[1] g := hΓ.v049081 h0 h0
  have w728137 : ((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g * g ^ g ≤ Γ^[5] g :=
    hΓ.v904578 w762611 (hΓ.up hgg (by norm_num))
  have h2 : 2 ^ g ≤ Γ^[1] g := hΓ.w089393 h0
  exact hΓ.v904578 (hΓ.up h2 (by norm_num)) w728137

end w789338

open w343288 w789338 in
theorem w225929 {Γ : ℕ → ℕ} (hΓ : w767388 Γ) {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} (G : ω.w606158) {g : ℕ} (hr : r + 1 ≤ g)
    (E : Type) [Field E] [Algebra k E] :
    ∃ S : Finset (AddSubgroup (G.v294081 E)), S.card ≤ Γ^[9] g ∧ ∀ H, G.w635951 g H → H ∈ S := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  classical
  let w982388 : Ideal (MvPolynomial (Fin (r + 1)) E) → Set (G.v294081 E) := fun J =>
    {p | ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → q ∈ J → aeval p.1.rep q = 0}
  let B : (T : Finset (Fin (r + 1))) → Finset (MvPolynomial (Option T) ℤ) := fun T =>
    (w998951 (Option T) g).toFinset
  let roots : (T : Finset (Fin (r + 1))) → (Fin (r + 1) → MvPolynomial (Option T) ℤ) →
      Finset (Fin (r + 1) → AlgebraicClosure (FractionRing (MvPolynomial T E))) := fun T hs =>
    Fintype.piFinset fun l =>
      ((w165129 (E := E) T (hs l)).aroots (AlgebraicClosure (FractionRing (MvPolynomial T E)))).toFinset
  let w599013 : (T : Finset (Fin (r + 1))) → (Fin (r + 1) → AlgebraicClosure (FractionRing (MvPolynomial T E))) →
      Ideal (MvPolynomial (Fin (r + 1)) E) := fun T α =>
    (RingHom.ker (eval₂Hom (algebraMap (FractionRing (MvPolynomial T E))
      (AlgebraicClosure (FractionRing (MvPolynomial T E)))) α)).comap
        (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E))))
  let inner : Finset (Fin (r + 1)) → Finset (Set (G.v294081 E)) := fun T =>
    (Fintype.piFinset fun _ : Fin (r + 1) => B T).biUnion fun hs =>
      (roots T hs).image fun α => w982388 (w599013 T α)
  let Sets : Finset (Set (G.v294081 E)) := Finset.univ.biUnion inner
  set N := (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)
  have hg : 1 ≤ g := by omega
  have w128625 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hinner : ∀ T, (inner T).card ≤ N ^ g * g ^ g := fun T => by
    have hroots : ∀ hs ∈ Fintype.piFinset fun _ : Fin (r + 1) => B T, (roots T hs).card ≤ g ^ (r + 1) :=
      fun hs w136683 => by
      rw [Fintype.card_piFinset]
      calc ∏ l, ((w165129 (E := E) T (hs l)).aroots _).toFinset.card ≤ ∏ _l : Fin (r + 1), g :=
            Finset.prod_le_prod fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans ((w524241 T (hs l)).trans
                  ((Set.Finite.mem_toFinset (w998951 (Option T) g)).1
                    (Fintype.mem_piFinset.1 w136683 l)).1)))
        _ = g ^ (r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB : (B T).card ≤ N := by
      refine w979340.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
      have := T.card_le_univ
      simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_fin] at this ⊢
      omega
    calc (inner T).card
        ≤ ∑ hs ∈ Fintype.piFinset (fun _ : Fin (r + 1) => B T), ((roots T hs).image _).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _hs ∈ Fintype.piFinset (fun _ : Fin (r + 1) => B T), g ^ (r + 1) :=
          Finset.sum_le_sum fun hs w136683 => Finset.card_image_le.trans (hroots hs w136683)
      _ = (B T).card ^ (r + 1) * g ^ (r + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ N ^ g * g ^ g := Nat.mul_le_mul
          ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right w128625 hr))
          (Nat.pow_le_pow_right hg hr)
  have w509786 : Sets.card ≤ Γ^[9] g := by
    calc Sets.card ≤ ∑ T, (inner T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T : Finset (Fin (r + 1)), N ^ g * g ^ g := Finset.sum_le_sum fun T _ => hinner T
      _ = 2 ^ (r + 1) * (N ^ g * g ^ g) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      _ ≤ 2 ^ g * (N ^ g * g ^ g) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr)
      _ ≤ Γ^[6] g := v708517 hΓ g
      _ ≤ Γ^[9] g := hΓ.w324033 (by norm_num) le_rfl
  refine ⟨Sets.preimage (fun H : AddSubgroup (G.v294081 E) => (H : Set (G.v294081 E)))
    (SetLike.coe_injective.injOn), ?_, fun H hH => ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn (fun H : AddSubgroup (G.v294081 E) => (H : Set (G.v294081 E)))
      (fun H hH => Finset.mem_preimage.1 hH) SetLike.coe_injective.injOn) w509786
  rw [Finset.mem_preimage]
  obtain ⟨L, _, _, _, _, δ, o, b, T, hb, -, hind, hsize, hmem⟩ := hH
  choose hs w713276 w700477 w000881 using hsize
  have hg' : Function.Injective (aeval fun t : T => b t : MvPolynomial T E →ₐ[E] L) :=
    algebraicIndependent_iff_injective_aeval.1 hind
  set φ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial T E)) hg' with hφ
  set ψ := eval₂Hom (φ : FractionRing (MvPolynomial T E) →+* L) b with hψ
  have w249483 : ∀ t : T, φ (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t)) = b t := fun t => by
    simp [hφ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have hcomap : (RingHom.ker ψ).comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E)))) =
      RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L) := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe]
    rw [hψ, coe_eval₂Hom, eval₂_map, AlgHom.comp_algebraMap, aeval_def]
  have hrel : w673190 T hs ≤ RingHom.ker ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [v748800]
    rw [w104209]
    convert w000881 l using 3
    funext o
    cases o <;> simp [hψ, w249483]
  set K := FractionRing (MvPolynomial T E)
  set P := RingHom.ker ψ with hP
  haveI : P.IsPrime := RingHom.ker_isPrime ψ
  have w168011 : ∀ l, Polynomial.aeval (Ideal.Quotient.mk P (X l)) (w165129 T (hs l)) = 0 := fun l => by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, Polynomial.aeval_algHom_apply, ← w273124,
      Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hrel (Ideal.subset_span ⟨l, rfl⟩))
  haveI : Algebra.IsIntegral K (MvPolynomial (Fin (r + 1)) K ⧸ P) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have := isIntegral_algebraMap (R := K) (A := MvPolynomial (Fin (r + 1)) K ⧸ P) (x := c)
      rwa [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at this
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p l hp =>
      rw [map_mul]
      exact hp.mul (IsAlgebraic.isIntegral ⟨w165129 T (hs l), w271673 T (w713276 l), w168011 l⟩)⟩
  haveI : IsDomain (MvPolynomial (Fin (r + 1)) K ⧸ P) := Ideal.Quotient.isDomain P
  haveI : Module.IsTorsionFree K (MvPolynomial (Fin (r + 1)) K ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K _).injective
  haveI : Module.IsTorsionFree K (AlgebraicClosure K) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K _).injective
  let f := IsAlgClosed.lift (M := AlgebraicClosure K) (R := K) (S := MvPolynomial (Fin (r + 1)) K ⧸ P)
  let α : Fin (r + 1) → AlgebraicClosure K := fun l => f (Ideal.Quotient.mk P (X l))
  have hfα : eval₂Hom (algebraMap K (AlgebraicClosure K)) α = (f : _ →+* AlgebraicClosure K).comp
      (Ideal.Quotient.mk P) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · simp only [coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
    · simp [α]
  have hmax : P.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (isField_of_isIntegral_of_isField' (Field.toIsField K))
  have w441061 : RingHom.ker (eval₂Hom (algebraMap K (AlgebraicClosure K)) α) = P := by
    rw [hfα]
    refine (hmax.eq_of_le (RingHom.ker_ne_top _) fun x hx => ?_).symm
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  have w181343 : (H : Set (G.v294081 E)) = w982388 (w599013 T α) := by
    show _ = w982388 ((RingHom.ker (eval₂Hom (algebraMap K (AlgebraicClosure K)) α)).comap _)
    rw [w441061, hP, hcomap]
    obtain ⟨u, hu, hrep⟩ := hb.w317189 (w473788.v294081.w627354 δ)
    ext p
    simp only [w982388, Set.mem_setOf_eq, SetLike.mem_coe, hmem p, w473788.v294081.w440010]
    refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => imp_congr_left ?_
    rw [RingHom.mem_ker, hrep, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]
  rw [w181343]
  refine Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨hs, ?_, Finset.mem_image.2 ⟨α, ?_, rfl⟩⟩⟩
  · exact Fintype.mem_piFinset.2 fun l => (Set.Finite.mem_toFinset (w998951 (Option T) g)).2 (w700477 l)
  · refine Fintype.mem_piFinset.2 fun l => Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2
      ⟨w271673 T (w713276 l), ?_⟩)
    show Polynomial.aeval (f (Ideal.Quotient.mk P (X l))) _ = 0
    rw [Polynomial.aeval_algHom_apply, w168011 l, map_zero]

end w387988.w430892
