module
public import P.M03898
public import P.M60464
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]

structure w008291 (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  w508246 : 2 ≤ w236986 k K
  w346957 : w903725 k ξ
  ne_zero : s ≠ 0
  w720516 : (w269440 k ξ)⁻ = w269440 k s + ((4 : ℕ) : ℤ) • w963748 k ξ
  w595605 : ∀ P : v921748 k K, -1 ≤ P.v121985 ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : v921748 k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.v121985 (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [w523590 k K] in
private theorem w821495 (P : v921748 k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.v121985 (∏ i ∈ u, f i) = ∑ i ∈ u, P.v121985 (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [v921748.v121985]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.v232594 hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem w084879 (f : K) (P : v921748 k K) : (w269440 k f)⁻ P = max (-P.v121985 f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, w042603]

private theorem w121903 (f : K) (P : v921748 k K) : (w269440 k f)⁺ P = max (P.v121985 f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, w042603]

omit [w523590 k K] in
private theorem w662759 {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [w148549] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem w931683 {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : v921748 k K) (hP : P.v121985 x = -1) (b : k) :
    P.v121985 (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : w385141 k K => D P) (w611854 (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [w084879, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [w523590 k K] in
theorem w008291.v341076 (h : w008291 ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.w346957.1 ⟨_, hd, e⟩

theorem w008291.w037176 (h : w008291 ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ w943667 k ξ w ∧ ∀ (P : v921748 k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.v121985 η + w * w963748 k ξ P = 1 := by
  have hξ := h.w346957
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with w467053
  have w592256 : Transcendental k t := (w278631 hξ.1 hπ).1
  have hdt : w093574 k ξ t = aeval ξ (derivative π) := by
    rw [w467053, Derivation.map_aeval, w853243 hξ, smul_eq_mul, mul_one]
  have w082701 : w903725 k t := (w646193 hξ).2 (hdt ▸ h.v341076)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    w148549.1 w592256 ⟨c, (sub_eq_zero.1 e).symm⟩
  have w728137 : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have w458178 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero w728137 (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : v921748 k K, P.v121985 η + w * w963748 k ξ P =
      ∑ i, P.v121985 (t - algebraMap k K (a i)) + m * max (-P.v121985 ξ) 0 - w084503 k t P := by
    intro P
    have e1 := congrArg P.v121985 hη
    rw [P.v232594 w458178 h.v341076, P.v232594 w728137 (pow_ne_zero _ h.ne_zero),
      w821495 P _ _ fun i _ => hsub _, ← zpow_natCast, P.w674486] at e1
    have e2 := congrArg (fun D : w385141 k K => D P) (w101210 hξ w082701)
    simp only [Finsupp.add_apply, w042603, w038727 w082701, hdt] at e2
    have w694113 := congrArg (fun D : w385141 k K => D P) h.w720516
    simp only [w084879, Finsupp.add_apply, Finsupp.smul_apply, w042603, smul_eq_mul] at w694113
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * w694113 + w963748 k ξ P * hw'
  have main : ∀ P : v921748 k K, 0 ≤ P.v121985 η + w * w963748 k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.v121985 η + w * w963748 k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.v121985 ξ) 0 = 0 := by
        have := (P.w866371 ξ).2 hx1
        omega
      have w038255 : P.1 t ≤ 1 := w814209 P hx1 π
      set c := P.ev t with w215133
      have hc := P.w350113 w038255
      have he := (P.v456744 (hsub c)).2 hc
      have hD : w084503 k t P = P.v121985 (t - algebraMap k K c) - 1 := by
        have := (w603569 P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.v121985 (t - algebraMap k K (a i)) := fun i =>
        (P.w866371 _).2 ((P.1.map_sub _ _).trans (max_le w038255 (w425345 P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.v121985 (t - algebraMap k K (a i)) = P.v121985 (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have w713276 : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have w573381 : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ w713276]; exact hc), P.2.2 _ w713276]
          simp [v921748.v121985, w573381]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.w362701 hi), hN, hD]
        omega
    · have hneg : P.v121985 ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.w866371 ξ).1 (not_lt.1 hc))
      have hx := h.w595605 P
      have hxe : P.v121985 ξ = -1 := by omega
      have hp : ∀ b : k, P.v121985 (t - algebraMap k K b) = -d := fun b => by
        rw [w931683 hπ P hxe b, h.natDegree_eq]
      have hD : w084503 k t P = -d - 1 := by
        have w846707 : t ≠ 0 := by simpa using hsub 0
        have w782733 : P.v121985 t = -d := by simpa using hp 0
        have := (w603569 P w846707 (by rw [w782733]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [w084503, this, w782733]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.v456744 (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨w458178, ?_, fun P i hi => (main P).2 i hi⟩
  rw [w943667, w904456 w458178]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem w008291.v288850 (h : w008291 ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (w269440 k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * w236986 k K - 8) * d : ℕ) ∧
      (∀ P : v921748 k K, P.v121985 (aeval ξ π - algebraMap k K b) ≤ ((8 * w236986 k K - 8) * d : ℕ)) ∧
      Finite {P : v921748 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : v921748 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * w236986 k K - 8) * d := by
  have hξ := h.w346957
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨w592256, hfin⟩ := w278631 hξ.1 hπ
  have hs := w662759 w592256 b
  have w029106 : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have w795580 : (finrank k⟮ξ⟯ K : ℤ) = 8 * w236986 k K - 8 := by
    rw [← w674317 hξ.1, h.w720516, map_add, w559978, zero_add, map_zsmul, (w408814 hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.w508246
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * w236986 k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * w236986 k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have w859636 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * w236986 k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with w059655
  have hsupp : {P : v921748 k K | P.1 f < 1} ⊆ ((w269440 k f)⁺.support : Set (v921748 k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, w121903]
    have := (P.v456744 w029106).2 hP
    omega
  have hcard : ((w269440 k f)⁺.support.card : ℤ) ≤ (w269440 k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [w121903] at this ⊢
    push_cast
    omega
  refine ⟨w029106, by rw [w978816 hs, w859636], fun P => hrank ▸ w626574 w592256 P b,
    ((w269440 k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : v921748 k K // P.1 f < 1} ≤ (w269440 k f)⁺.support.card := by
    have := Nat.card_mono (w269440 k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((w269440 k f)⁺.support : Set (v921748 k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (w269440 k f)⁺.degree = (((8 * w236986 k K - 8) * d : ℕ) : ℤ) := by rw [w978816 hs, w859636]
  have : ((w269440 k f)⁺.support.card : ℤ) ≤ (((8 * w236986 k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end w439130.w250134
