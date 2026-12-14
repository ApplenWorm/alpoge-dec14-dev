module
public import P.M16508
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace w439130.w642147.w451509

open MvPolynomial w439130.V.w618655

namespace w930078

theorem w775949 {σ : Type} {r : ℕ} {H : MvPolynomial σ ℤ} (hH : v992012 r H) (m : σ →₀ ℕ) :
    (H.coeff m).natAbs ≤ 2 ^ r := by
  by_cases hm : m ∈ H.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hH.2
  · rw [notMem_support_iff.1 hm]
    simp

theorem w238271 {σ : Type} {r : ℕ} {H : MvPolynomial σ ℤ} (hH : v992012 r H) {m : σ →₀ ℕ}
    (hm : H.coeff m ≠ 0) (i : σ) : m i ≤ r := by
  have h1 := le_totalDegree (mem_support_iff.2 hm)
  have h2 : m i ≤ m.sum fun _ e => e := by
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  exact h2.trans (h1.trans hH.1)

def w756103 {σ : Type} [Fintype σ] (r : ℕ) (H : MvPolynomial σ ℤ) (g : σ → Fin (r + 1)) : ℤ :=
  H.coeff (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))

theorem w693435 (σ : Type) [Fintype σ] (r : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 r H}.Finite ∧
      {H : MvPolynomial σ ℤ | v992012 r H}.ncard ≤ w075984 (Fintype.card σ) r := by
  classical
  let t : Finset ((σ → Fin (r + 1)) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 ^ r : ℤ)) (2 ^ r)
  have hmaps : Set.MapsTo (w756103 r) {H : MvPolynomial σ ℤ | v992012 r H} (t : Set _) := by
    intro H hH
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro g
    rw [Finset.mem_Icc]
    have h := w775949 (r := r) hH (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))
    have h' : |H.coeff (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))| ≤ 2 ^ r := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    exact abs_le.1 h'
  have hinj : Set.InjOn (w756103 r) {H : MvPolynomial σ ℤ | v992012 r H} := by
    intro H hH H' w837062 he
    ext m
    by_cases hm : ∀ i, m i ≤ r
    · have h := congrFun he fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      have hm' : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (r + 1)) : ℕ)) =
          m := by
        ext i
        simp
      simpa only [w756103, hm'] using h
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have h1 : H.coeff m = 0 := by
        by_contra h
        exact absurd (w238271 hH h i) (not_le.2 hi)
      have h2 : H'.coeff m = 0 := by
        by_contra h
        exact absurd (w238271 w837062 h i) (not_le.2 hi)
      rw [h1, h2]
  have hcard : (t : Set ((σ → Fin (r + 1)) → ℤ)).ncard = w075984 (Fintype.card σ) r := by
    rw [Set.ncard_coe_finset]
    simp only [t]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, Fintype.card_fun, Fintype.card_fin,
      w075984]
    congr 1
    have : (2 : ℤ) ^ r + 1 - -2 ^ r = ((2 ^ (r + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_injOn hmaps hinj t.finite_toSet, ?_⟩
  rw [← hcard]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj t.finite_toSet

theorem w300685 {m m' : ℕ} (h : m ≤ m') (r : ℕ) : w075984 m r ≤ w075984 m' r :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right (Nat.succ_pos r) h)

variable {τ ι : Type}

def split (H : MvPolynomial (τ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ ι τ (rename Sum.swap H)

theorem w835100 (H : MvPolynomial (τ ⊕ ι) ℤ) (μ : ι →₀ ℕ) (ν : τ →₀ ℕ) :
    ((split H).coeff μ).coeff ν = H.coeff (ν.sumElim μ) := by
  rw [split, coeff_coeff_sumAlgEquiv_apply_apply_apply, ← Finsupp.mapDomain_swap_sumElim,
    coeff_rename_mapDomain _ Sum.swap_leftInverse.injective]

theorem w963724 {H : MvPolynomial (τ ⊕ ι) ℤ} (h : split H = 0) : H = 0 := by
  have h' : rename Sum.swap H = 0 := (sumAlgEquiv ℤ ι τ).injective (by rw [map_zero]; exact h)
  exact rename_injective _ Sum.swap_leftInverse.injective (by rw [h', map_zero])

theorem w198968 {r : ℕ} {H : MvPolynomial (τ ⊕ ι) ℤ} (hH : v992012 r H) (μ : ι →₀ ℕ) :
    v992012 r ((split H).coeff μ) := by
  classical
  have hinj : ∀ ν₁ ∈ ((split H).coeff μ).support, ∀ ν₂ ∈ ((split H).coeff μ).support,
      ν₁.sumElim μ = ν₂.sumElim μ → ν₁ = ν₂ := by
    intro ν₁ _ ν₂ _ he
    ext t
    simpa using DFunLike.congr_fun he (Sum.inl t)
  constructor
  · rw [totalDegree]
    refine Finset.sup_le fun ν hν => ?_
    have w713276 : H.coeff (ν.sumElim μ) ≠ 0 := by
      rw [← w835100]
      exact mem_support_iff.1 hν
    have h := le_totalDegree (mem_support_iff.2 w713276)
    rw [Finsupp.sum_sumElim] at h
    exact le_trans (Nat.le_add_right _ _) (h.trans hH.1)
  · calc ∑ ν ∈ ((split H).coeff μ).support, (((split H).coeff μ).coeff ν).natAbs
        = ∑ ν ∈ ((split H).coeff μ).support, (H.coeff (ν.sumElim μ)).natAbs := by
          simp only [w835100]
      _ = ∑ m ∈ ((split H).coeff μ).support.image (fun ν => ν.sumElim μ), (H.coeff m).natAbs :=
          (Finset.sum_image (f := fun m => (H.coeff m).natAbs) hinj).symm
      _ ≤ ∑ m ∈ H.support, (H.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hm
          rw [mem_support_iff, ← w835100]
          exact mem_support_iff.1 hν
      _ ≤ 2 ^ r := hH.2

theorem w386575 (H : MvPolynomial (τ ⊕ ι) ℤ) : (split H).totalDegree ≤ H.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  obtain ⟨ν, hν⟩ : ∃ ν, ((split H).coeff μ).coeff ν ≠ 0 := by
    by_contra h
    push Not at h
    exact mem_support_iff.1 hμ (MvPolynomial.ext _ _ fun ν => by simpa using h ν)
  rw [w835100] at hν
  have h := le_totalDegree (mem_support_iff.2 hν)
  rw [Finsupp.sum_sumElim] at h
  exact le_trans (Nat.le_add_left _ _) h

theorem w889084 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  exact Finset.sup_le fun m hm => le_totalDegree (support_map_subset f p hm)

theorem w591127 {F : Type} [Field F] (ρ : τ → F) (x : ι → F) (H : MvPolynomial (τ ⊕ ι) ℤ) :
    eval x (map (aeval ρ).toRingHom (split H)) = aeval (Sum.elim ρ x) H := by
  have h : ((eval x).comp (map (aeval ρ).toRingHom)).comp
      ((sumAlgEquiv ℤ ι τ).toRingHom.comp (rename Sum.swap).toRingHom) = (aeval (Sum.elim ρ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro v
      cases v <;> simp
  exact RingHom.congr_fun h H

theorem w783871 {F : Type} [Field F] {r : ℕ} (ρ : τ → F)
    (hρ : ∀ G : MvPolynomial τ ℤ, v992012 r G → aeval ρ G = 0 → G = 0) {H : MvPolynomial (τ ⊕ ι) ℤ}
    (hH : v992012 r H) (h0 : H ≠ 0) : map (aeval ρ).toRingHom (split H) ≠ 0 := by
  intro hz
  refine h0 (w963724 (MvPolynomial.ext _ _ fun μ => ?_))
  have h := congrArg (fun p => p.coeff μ) hz
  simp only [coeff_map] at h
  rw [hρ _ (w198968 hH μ) (by simpa using h)]
  simp

end w930078

open w930078 in
theorem w268585 : w930078 := by
  intro k n r F _ ρ T hρ Y hY
  classical
  obtain ⟨hfin, hcard⟩ := w693435 (T ⊕ Fin n) r
  let S : Finset (MvPolynomial (T ⊕ Fin n) ℤ) := hfin.toFinset.filter (· ≠ 0)
  have hmem : ∀ H, H ∈ S ↔ v992012 r H ∧ H ≠ 0 := by
    intro H
    simp [S]
  have hS : S.card ≤ w075984 (k + 1 + n) r := by
    calc S.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {H : MvPolynomial (T ⊕ Fin n) ℤ | v992012 r H}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ w075984 (Fintype.card (T ⊕ Fin n)) r := hcard
      _ ≤ w075984 (k + 1 + n) r := by
          refine w300685 ?_ r
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          have := T.card_le_univ
          rw [Fintype.card_fin] at this
          omega
  let P : MvPolynomial (Fin n) F := ∏ H ∈ S, map (aeval fun t : T => ρ t).toRingHom (split H)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    w783871 _ hρ ((hmem H).1 hH).1 ((hmem H).1 hH).2
  have w795580 : P.totalDegree < Y.card := by
    refine lt_of_le_of_lt ?_ hY
    calc P.totalDegree ≤ ∑ H ∈ S, (map (aeval fun t : T => ρ t).toRingHom (split H)).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _H ∈ S, r := Finset.sum_le_sum fun H hH =>
          (w889084 _ _).trans ((w386575 H).trans ((hmem H).1 hH).1.1)
      _ = S.card * r := by simp
      _ ≤ w892680 (k + 1 + n) r := Nat.mul_le_mul_right r hS
  obtain ⟨x, w364623, hx⟩ : ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧ eval x P ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hP0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Y)
      (fun i => (degreeOf_le_totalDegree P i).trans_lt w795580) hno)
  refine ⟨x, w364623, fun H hH hz => ?_⟩
  by_contra h0
  simp only [P, map_prod, Finset.prod_ne_zero_iff] at hx
  have h := hx H ((hmem H).2 ⟨hH, h0⟩)
  rw [w591127] at h
  exact h hz

end w439130.w642147.w451509
