module
public import P.M09498
public import P.M51890

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] [IsAlgClosed k] [w523590 k K]

def w645089 (a : w274735 p k) (t : K) : K :=
  algebraMap k K (w934332 a) + v978183 p (t - algebraMap k K (w038842 a)) (algebraMap k K (w038842 a))

open Classical in
def w222366 (t : K) (a : k) (f : K) : v921748 k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : w794575 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w420794 {φ : M.Lift} {t : A} {a : w274735 p k}
    (h : φ.v645221 (t - algebraMap (w274735 p k) A a) = 0) : φ.v645221 t = w645089 a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (w274735 p k) A a)]
  rw [φ.w421057, h, φ.w335219, map_sub, M.w539188, zero_add, w645089]

theorem w901597.w792952 (F : w901597 M E) (hx : w903725 k M.v929462)
    (hc : ∀ P : v921748 k K, M.w636625 E P) {t : A} (ht : w903725 k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → w274735 p k} (ha : Function.Injective fun i => w038842 (a i))
    (w061005 : ∀ (i : ι) (P : v921748 k K), P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1 →
      M.w611105 E P (t - algebraMap (w274735 p k) A (a i)) ∧
        ((P.v121985 (M.red t - algebraMap k K (w038842 (a i))) : ℤ) : k) ≠ 0)
    (w937357 : ∀ P : v921748 k K, 1 < P.1 (M.red t) → M.w611105 E P t ∧ ((P.v121985 (M.red t) : ℤ) : k) ≠ 0)
    (w220781 : ∀ P : v921748 k K, (∀ i, P.1 (M.red t - algebraMap k K (w038842 (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.w557198 E P ∧ w963748 k (M.red t) P = 0)
    {h : K} (hh : h ∈ w943667 k M.v929462 (p + 1)) :
    F.w342140 h = ∑ i, w081683 k (M.red t) (w222366 (M.red t) (w038842 (a i))
      (h / w093574 k M.v929462 (M.red t) ^ (p + 1) * w645089 (a i) (M.red t))) := by
  classical
  have w418967 : ∀ i, M.red (t - algebraMap (w274735 p k) A (a i)) = M.red t - algebraMap k K (w038842 (a i)) :=
    fun i => by rw [map_sub, M.w539188]
  have hdt : w093574 k M.v929462 (M.red t) ≠ 0 := (w646193 hx).1 ht
  have hdi : ∀ i, w093574 k M.v929462 (M.red (t - algebraMap (w274735 p k) A (a i))) ≠ 0 := fun i => by
    rwa [w418967, map_sub, Derivation.map_algebraMap, sub_zero]
  have w713276 : ∀ i, M.red t - algebraMap k K (w038842 (a i)) ≠ 0 := fun i h0 => hdi i (by rw [w418967, h0, map_zero])
  have hconst : ∀ (P : v921748 k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : v921748 k K) (i j : ι), P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (w038842 (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (w038842 (a i) - w038842 (a j)) =
        (M.red t - algebraMap k K (w038842 (a j))) - (M.red t - algebraMap k K (w038842 (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨w190294, hφt⟩ := M.w603344 hdt
  choose φ hφ using fun i => M.w603344 (hdi i)
  obtain ⟨ψ, w366857, w032352⟩ : ∃ ψ : v921748 k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1) → ψ P = w190294 := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1 then φ hP.choose else w190294,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (w038842 (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (w038842 (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.v024771 E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.v024771 E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := w061005 i P hi
      rw [← w418967 i] at hb
      rw [w366857 P i hi]
      exact w794575.w611105.v905599 hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [w032352 P hP]
      by_cases w618899 : 1 < P.1 (M.red t)
      · exact w794575.w611105.v905599 hx (w937357 P w618899).1 (w937357 P w618899).2 hex hφt
      · rw [not_lt] at w618899
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (w038842 (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le w618899 (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, w157548⟩ := w220781 P h1 w618899
        refine w794575.v024771.w700853 hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : w385141 k K => D P) (w101210 hx ht)
        simp only [Finsupp.add_apply, w042603, w157548] at this
        rw [P.w719894 hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).v645221 t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => v926655 (w713276 i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [w032352 P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, w222366 (M.red t) (w038842 (a i))
      (h / w093574 k M.v929462 (M.red t) ^ (p + 1) * w645089 (a i) (M.red t)) ∈ w365380 k K := fun i =>
    w929163 ((v926655 (w713276 i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [w222366, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.w712899 hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (w283468 ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (w038842 (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [w222366, hi, ↓reduceIte, w366857 P i hi, w420794 (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (w038842 (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [w222366, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [w032352 P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [w222366, hP i, ↓reduceIte]).symm

end w439130.w250134
