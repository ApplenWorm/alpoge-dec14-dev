module
public import P.M02675

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

def w440527 {η : Type} (σ : w935068 g 2 → w935068 g M) :
    MvPolynomial (w935068 g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def w875034 {η : Type} (n : (w935068 g 2 → w935068 g M) → ℤ) :
    MvPolynomial (w935068 g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * w440527 σ

namespace w466598

variable (P : w466598 g M)

private theorem w870290 : Fintype.card (w935068 g 2) = 4 ^ g := by
  simp only [w935068, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem w531750 (i : P.v185394) : w677134 (P.v668546 i) (P.w763552 i) := by
  rcases i with a | y
  · exact w016911 (w246717 M a)
  · exact P.w857739 y

private theorem w621684 (a : w935068 g M) : w131093 M a ∈ w407475 g M :=
  Subalgebra.mem_map.2 ⟨w252331 M a, w343485 M a, rfl⟩

private theorem w547991 (i : P.v185394) : P.w763552 i ∈ w165526 g M := by
  rcases i with a | y
  · exact w860980 g M (w621684 a)
  · exact P.w859859 y

private theorem w708864 (i : P.v185394) : IsIntegral (w407475 g M) (P.w763552 i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨w131093 M a, w621684 a⟩ : w407475 g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (w935068 g M) ℤ →+* w407475 g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨w131093 M a, w621684 a⟩
    have hφ : (algebraMap (w407475 g M) (w951984 g)).comp φ =
        eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem w767662 (Q : MvPolynomial P.v185394 ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.v185394 ℤ), 0 < n ∧ aeval P.w763552 G = n * aeval P.w763552 Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (w951984 g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem w403804 (n : (w935068 g 2 → w935068 g M) → ℤ) :
    (w875034 (η := P.η) n).IsWeightedHomogeneous P.v668546 (4 ^ g) := by
  unfold w875034
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.v668546) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.v185394 ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.v668546 (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, w870290, smul_eq_mul, mul_one] at h
  exact h

theorem w423736 (σ : w935068 g 2 → w935068 g M) :
    aeval P.w763552 (w440527 (η := P.η) σ) =
      algebraMap (w034115 g) (w951984 g) (w890875 M σ).1 := by
  simp [w440527, w890875, w763552, w131093, map_prod]

theorem w803989 (n : (w935068 g 2 → w935068 g M) → ℤ) :
    aeval P.w763552 (w875034 (η := P.η) n) = algebraMap (w034115 g) (w951984 g) (w692956 M n) := by
  simp only [w875034, w692956, map_sum, map_mul, w423736, eq_intCast, map_intCast]

theorem w216790 {G : MvPolynomial P.v185394 ℤ} (hG : G ∈ P.v714870) (m : ℕ) :
    weightedHomogeneousComponent P.v668546 m G ∈ P.v714870 := by
  exact RingHom.mem_ker.2 (w327363 P.w531750 (RingHom.mem_ker.1 hG) m)

theorem w442569 {G : MvPolynomial P.v185394 ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.v668546 d) : w677134 d (aeval P.w763552 G) := by
  exact _root_.w439130.w611278.w442569 P.w531750 hG

theorem w298428 {F : w034115 g} (hF : F ∈ w666587 g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.v185394 ℤ), 0 < n ∧
      aeval P.w763552 G = n * algebraMap (w034115 g) (w951984 g) F := by
  have hmem : algebraMap (w034115 g) (w951984 g) F ∈ P.ring :=
    P.w362094 (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.w767662 Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem w368163 {F : w034115 g} (hF : F ∈ w666587 g M) {d : ℕ}
    (hd : w912376 d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.v185394 ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.v668546 d ∧
      aeval P.w763552 G = n * algebraMap (w034115 g) (w951984 g) F := by
  obtain ⟨n, G, hn, e⟩ := P.w298428 hF
  refine ⟨n, weightedHomogeneousComponent P.v668546 d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (w034115 g) (w951984 g) F
  let s := insert d (Finset.range (weightedTotalDegree P.v668546 G + 1))
  let x : ℕ → w951984 g := fun m => aeval P.w763552 (weightedHomogeneousComponent P.v668546 m G) +
    if m = d then ((-1 : ℤ) : w951984 g) * (((n : ℤ) : w951984 g) * y) else 0
  have hx : ∀ m ∈ s, w677134 m (x m) := by
    intro m _
    have hc := P.w442569
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.v668546) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((w016911 hd).v172046 n).v172046 (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.v668546 m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.v668546 m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have w579418 : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := w677134.v450144 hx w579418 d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem w007966 (G : MvPolynomial P.v185394 ℤ) : aeval P.w763552 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem w299009 (G : MvPolynomial P.v185394 ℤ) :
    aeval P.w763552 G ∈ w165526 g M ∧ IsIntegral (w407475 g M) (aeval P.w763552 G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.w547991 i)
  · suffices h : aeval P.w763552 G ∈ integralClosure (w407475 g M) (w951984 g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.w708864 i)

end w466598

end w439130.w611278
