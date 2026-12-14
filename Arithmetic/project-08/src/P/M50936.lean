module
public import P.M43764
public import P.M94053
public import P.M91990

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField w439130.w843312 w439130.V

namespace w633038

section Point
variable {k F : Type} [Field k] [Field F] (z : v294081 k F)

theorem v013988 (u : z.A) : z.val u = z.φ u := by
  simp [v294081.val]

theorem w947792 (B : z.A[X]) : w972464 z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [w972464, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact v013988 z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem w462897 (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact w947792 z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem w682125 (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem w826547 [DecidableEq k] {T : k[X][X]} (hT : w067028.w270035 T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  w067028.w826547 _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (w067028.w323432 h0))⟩, rfl⟩

include hA in
theorem v768555 [DecidableEq k] {p : k[X]} (hp : w067028.w270035 (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := w826547 hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem w909904 {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem w612068 [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : w067028.w270035 (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply w909904 hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := w067028.w323432 (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem w558435 [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : w067028.w270035 T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply w909904 hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (w067028.w323432 (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem w835285 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem w760064 {k F : Type} [Field k] [Field F] [DecidableEq k] {z : v294081 k F} {S : Finset k}
    (h : w451606 z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem w188078 {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have w795580 : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at w795580; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at w795580; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have w055743 : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := w359663.w722098 _ _ hS a
  obtain ⟨β, hβ, hB⟩ := w359663.w722098 _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have w200117 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have w391557 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    w200117 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    w391557 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit w055743 hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open w067028 in
theorem w211315 {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : v294081 k F), w451606 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), w030724 F K →
        ¬ w887255 (spec z G) t y := by
  classical
  set S := w270035 A ∪ w270035 B ∪ w270035 (C d) ∪ w270035 G with w457018
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [w457018, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact w902157 h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨w279884, hinv⟩ := w760064 hz
  have hsA : w270035 A ⊆ S := fun s hs => by simp [w457018, hs]
  have hsB : w270035 B ⊆ S := fun s hs => by simp [w457018, hs]
  have w361782 : w270035 (C d) ⊆ S := fun s hs => by simp [w457018, hs]
  have hsG : w270035 G ⊆ S := fun s hs => by simp [w457018, hs]
  obtain ⟨A', hA'⟩ := w826547 w279884 hsA
  obtain ⟨B', hB'⟩ := w826547 w279884 hsB
  obtain ⟨d', hd'⟩ := v768555 w279884 w361782
  obtain ⟨G', hG'⟩ := w826547 w279884 hsG
  have w062385 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ w062385
  have w759487 : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', w462897] at hM
  have w143579 : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective w062385]
  have w600512 : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective w062385]
  exact w359663.w418691 z.φ w759487 (w143579 ▸ hA) (w600512 ▸ hB)
    (w612068 hS hinv hd' hd w361782)
    (w558435 hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (w558435 hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open w067028 in
theorem w975479 {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : w887255 G t y) (hnc : ¬ w030724 k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : v294081 k F), w451606 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), w030724 F K' →
        ¬ w887255 (spec z G) t' y' := by
  classical
  obtain ⟨x, w183303, w488256⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, v245173 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, w313846⟩ := w183303
  obtain ⟨P, b, w055743, hPdeg, hPx⟩ := w440434 hM x
  obtain ⟨E, Q, w076856, w089491⟩ := w439489 hM (H := w475112 μ P b μ.natDegree)
    (by rw [w974431 μ P b le_rfl hPx, w313846, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply w488256 c
    have hb' := w765690 hM.transcendental w055743
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := w641256 w055743 hPb
  set S := w270035 P ∪ w270035 (C b) ∪ w270035 (C μ) ∪ w270035 (C E) ∪ w270035 Q ∪ w270035 G ∪
    {w774583 P b j i b.natDegree} with w457018
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [w457018, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact w902157 h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' w459568 hM' => ?_⟩
  obtain ⟨w279884, hinv⟩ := w760064 hz
  have hsP : w270035 P ⊆ S := fun s hs => by simp [w457018, hs]
  have w718680 : w270035 (C b) ⊆ S := fun s hs => by simp [w457018, hs]
  have hsμ : w270035 (C μ) ⊆ S := fun s hs => by simp [w457018, hs]
  have w036893 : w270035 (C E) ⊆ S := fun s hs => by simp [w457018, hs]
  have w034466 : w270035 Q ⊆ S := fun s hs => by simp [w457018, hs]
  have hsG : w270035 G ⊆ S := fun s hs => by simp [w457018, hs]
  obtain ⟨P', hP'⟩ := w826547 w279884 hsP
  obtain ⟨Q', hQ'⟩ := w826547 w279884 w034466
  obtain ⟨G', hG'⟩ := w826547 w279884 hsG
  obtain ⟨b', hb'⟩ := v768555 w279884 w718680
  obtain ⟨μ', hμ'⟩ := v768555 w279884 hsμ
  obtain ⟨E', w745764⟩ := v768555 w279884 w036893
  have w062385 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ w062385
  have w759487 : C E' * w475112 μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, w907348, coe_mapRingHom, w745764, hμ', hP', hb', hG', hQ',
      w089491]
  rw [← hG', w462897] at hM'
  have w624925 := w835285 _ (w612068 hS hinv w745764 w076856 w036893)
  have w165211 := w835285 _ (w612068 hS hinv hb' w055743 w718680)
  have w189412 := w835285 _ (w612068 hS hinv hμ' hμ0 hsμ)
  have w003255 := w835285 _
    (w558435 hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have w944467 : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ w003255, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact w062385)]
  have w639992 : C (E'.map z.φ) * w475112 (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) w759487
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, w907348, coe_mapRingHom] at this
  have w000881 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') w639992
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at w000881
  have hbt := w765690 hM'.transcendental w165211
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have w047508 : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [w974431 _ _ _ w047508 hx'] at w000881
  have w432456 : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp w000881 with h | h
    · exact absurd h (w765690 hM'.transcendental w624925)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := w459568.2 x' ⟨μ'.map z.φ, w189412, w432456⟩
  have w579418 : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply w745193 hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective w062385]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := w944467.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((w774583 P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((w774583 P' b' j i b.natDegree : z.A) : k) = z.A.subtype (w774583 P' b' j i b.natDegree) from rfl,
      ← w431819, hP', hb']
    simp [w457018]
  apply w909904 hS hinv hmem
  rw [← w431819, sub_eq_zero.mp w579418, w038828]

end w633038

open w633038 in
theorem w676535 : w633038 := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), w030724 k K ∧ w887255 G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := w682125 z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := w359663.w423894 G hpos hirr
    exact w975479 hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := w188078 G hpos hirr
    exact w211315 hd hA hB hAB

end w387988.w897473
