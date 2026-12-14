import Mathlib
import P.M70059
import P.M68187
import P.M04783

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w598703.w645496

open w211692.S.w156001 AlgebraicIndependent

noncomputable section

theorem w063903 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    w211692.v857391 C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem w447801 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((w598703.w627172 C x : ℕ) : ℕ∞) = w211692.v857391 C (Set.range x) :=
  ENat.coe_toNat (w063903 x)

theorem w712067 {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    w598703.w627172 C y ≤ w598703.w627172 C x := by
  have key : w211692.v857391 C (Set.range y) ≤ w211692.v857391 C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (w390394 (C := C) y I).1 hI.indep
    rw [w897039] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [w390394, w897039]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((w598703.w627172 C y : ℕ) : ℕ∞) ≤ ((w598703.w627172 C x : ℕ) : ℕ∞) := by
    rw [w447801, w447801]; exact key
  exact_mod_cast h2

theorem w734566 : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = w598703.w627172 C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((w598703.w627172 C x : ℕ) : ℕ∞) := by
      rw [w447801]; exact h1
    exact_mod_cast h2
  · exact (w390394 (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, w211692.S.w156001.v816072] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem w546646 {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    w598703.w857491 b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold w598703.w857491 w598703.w544947
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem w183343 : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, w598703.w857491 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      w598703.w627172 C (Sum.elim p y) + w598703.w627172 ℚ (w598703.w857491 b y) ≤ w598703.w627172 C p + w598703.w627172 ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (w598703.w857491 b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (w598703.w857491 b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := w936375 C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have w009678 := w936375 ℚ E (Set.range y) (Set.range (w598703.w857491 b y))
  rw [← hK1] at w009678
  have hb2 := w736230 ℚ E (Set.range (w598703.w857491 b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := w546646 (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := w588264 K1 K2 E (Set.range y)
  have hfin : ((w598703.w627172 C (Sum.elim p y) : ℕ) : ℕ∞) + ((w598703.w627172 ℚ (w598703.w857491 b y) : ℕ) : ℕ∞) ≤
      ((w598703.w627172 C p : ℕ) : ℕ∞) + ((w598703.w627172 ℚ y : ℕ) : ℕ∞) := by
    rw [w447801, w447801, w447801, w447801, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, w009678]
    calc w211692.v857391 C (Set.range p) + w211692.v857391 K2 (Set.range y) + w211692.v857391 ℚ (Set.range (w598703.w857491 b y))
        ≤ w211692.v857391 C (Set.range p) + w211692.v857391 K1 (Set.range y) + w211692.v857391 ℚ (Set.range (w598703.w857491 b y)) := by
          gcongr
      _ = w211692.v857391 C (Set.range p) + (w211692.v857391 ℚ (Set.range (w598703.w857491 b y)) + w211692.v857391 K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem w001194 {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem w938344 {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := w001194 G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem w156869 : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      w598703.w627172 ℚ (w598703.w857491 b x) = w598703.w627172 ℚ (w598703.w857491 b y) ∧ w598703.w627172 ℚ x = w598703.w627172 ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := w938344 x y h
  let w273546 : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker w273546
  haveI : I.IsPrime := RingHom.ker_isPrime w273546
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg w273546
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective w273546
  let w971534 : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have w483674 : ∀ q : MvPolynomial ι ℚ, w971534 (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have w280401 : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective w971534 := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [w483674] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let w112993 : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let w400888 : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, w112993 (t i) = x i := by
    intro i
    simp only [w112993, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (w280401 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have w722735 : ∀ i, w400888 (t i) = y i := by
    intro i
    simp only [w400888, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (w483674 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      w211692.v857391 ℚ (Set.range fun l => w112993 (u l)) = w211692.v857391 ℚ (Set.range fun l => w400888 (u l)) := by
    intro ν u
    have hr := w211692.S.w156001.w793569 ℚ E E' ν (fun l => w112993 (u l)) (fun l => w400888 (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff w112993 w112993.toRingHom.injective, map_eq_zero_iff w400888 w400888.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : w598703.w857491 b x = fun l => w112993 (w598703.w857491 b t l) := by
    funext l; simp only [w598703.w857491, w598703.w544947, map_prod, map_zpow₀, htx]
  have hpy : w598703.w857491 b y = fun l => w400888 (w598703.w857491 b t l) := by
    funext l; simp only [w598703.w857491, w598703.w544947, map_prod, map_zpow₀, w722735]
  have hx' : x = fun i => w112993 (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => w400888 (t i) := funext fun i => (w722735 i).symm
  constructor
  · unfold w598703.w627172; rw [hpx, hpy, transfer]
  · unfold w598703.w627172; rw [hx', hy', transfer]

theorem w471897 : w598703.w529457 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact w712067 x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact w156869 E E' ι κ x y b h
  · exact w183343
  · exact w734566

end

end w598703.w645496
