module
public import P.M64160

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset MvPolynomial w439130.V.w618655
open scoped Classical

private theorem w603358 (e m : ℕ) : {H : MvPolynomial (Fin m) ℤ | v992012 e H}.Finite := by
  let M : Finset (Fin m →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => e)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ s ∈ H.support, s ∈ M := by
    intro H hH s hs
    rw [Finset.mem_Iic, Finsupp.le_def]
    intro i
    simpa using (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ s,
      H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH s
    have habs : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
      · rw [notMem_support_iff.mp hs]
        simp
    have : |H.coeff s| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact abs_le.mp this
  let g : {H : MvPolynomial (Fin m) ℤ // v992012 e H} → (M → Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) :=
    fun H s => ⟨H.1.coeff s, hcoeff H.1 H.2 s⟩
  have hg : Function.Injective g := by
    rintro ⟨H, hH⟩ ⟨H', w837062⟩ w331155
    refine Subtype.ext (MvPolynomial.ext _ _ fun s => ?_)
    by_cases hs : s ∈ M
    · exact congrArg Subtype.val (congrFun w331155 ⟨s, hs⟩)
    · rw [notMem_support_iff.mp fun h => hs (hsupp H hH s h),
        notMem_support_iff.mp fun h => hs (hsupp H' w837062 s h)]
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg)

private theorem w262656 {K : Type} [Field K] [CharZero K] {m e : ℕ} (H : MvPolynomial (Fin m) ℤ)
    (hH : H ≠ 0) (he : H.totalDegree ≤ e) (U : Fin m → Finset K) (R : ℕ) (hR : 1 ≤ R)
    (hU : ∀ j, R ≤ #(U j)) :
    #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R ≤ m * e * #(Fintype.piFinset U) := by
  set p : MvPolynomial (Fin m) K := map (Int.castRingHom K) H with hp
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, ← map_zero (map (Int.castRingHom K)), (map_injective _ hinj).eq_iff]
    exact hH
  have w795580 : ∀ i, degreeOf i p ≤ e := by
    intro i
    have : degreeOf i p < e + 1 := by
      rw [degreeOf_lt_iff (Nat.succ_pos e)]
      intro s hs
      rw [hp, support_map_of_injective _ hinj] at hs
      exact Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans he))
    omega
  have w000881 : ∀ u : Fin m → K, aeval u H = eval u p := fun u => by
    rw [hp, eval_map, aeval_def, algebraMap_int_eq]
  have w780468 : ((Fintype.piFinset U).filter fun u => aeval u H = 0) =
      (Fintype.piFinset fun i => U i).filter fun u => eval u p = 0 := by
    simp only [w000881]
  have w240261 := schwartz_zippel_sum_degreeOf hp0 U
  rw [← w780468] at w240261
  have hpos : (0 : NNRat) < ∏ i, (#(U i) : NNRat) :=
    Finset.prod_pos fun i _ => by exact_mod_cast (hR.trans (hU i))
  have w157310 : (0 : NNRat) < R := by exact_mod_cast hR
  have hsum : ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ m * e / R := by
    calc ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ ∑ _i : Fin m, (e : NNRat) / R :=
          Finset.sum_le_sum fun i _ => div_le_div₀ (by positivity) (by exact_mod_cast w795580 i) w157310
            (by exact_mod_cast hU i)
      _ = m * e / R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hq := w240261.trans hsum
  rw [div_le_div_iff₀ hpos w157310] at hq
  rw [Fintype.card_piFinset]
  exact_mod_cast hq

private theorem w903233 (e : ℕ) : ∀ m : ℕ, 1 + m * e ≤ (e + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have := w903233 e m
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (e + 1) this, Nat.zero_le (m * e ^ 2)]

private theorem w979340 (e m : ℕ) (s : Finset (MvPolynomial (Fin m) ℤ)) (hs : ∀ H ∈ s, v992012 e H) :
    #s ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := by
  let M : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin m => range (e + 1)).image Finsupp.equivFunOnFinite.symm
  have hM : #M ≤ (e + 1) ^ m := card_image_le.trans (by simp)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ x ∈ H.support, x ∈ M := by
    intro H hH x hx
    refine mem_image.2 ⟨⇑x, Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_), by simp⟩
    exact (monomial_le_degreeOf i hx).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ x, H.coeff x ∈ Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH x
    have habs : (H.coeff x).natAbs ≤ 2 ^ e := by
      by_cases hx : x ∈ H.support
      · exact (single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hx).trans hH.2
      · rw [notMem_support_iff.mp hx]
        simp
    have : |H.coeff x| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact mem_Icc.2 (abs_le.mp this)
  calc #s ≤ #(Fintype.piFinset fun _ : M => Icc (-(2 ^ e : ℤ)) (2 ^ e)) := by
        refine card_le_card_of_injOn (fun H x => H.coeff x) ?_ ?_
        · intro H hH
          exact Fintype.mem_piFinset.2 fun x => hcoeff H (hs H (mem_coe.1 hH)) x
        · intro H hH H' w837062 h
          refine MvPolynomial.ext _ _ fun x => ?_
          by_cases hx : x ∈ M
          · exact congrFun h ⟨x, hx⟩
          · rw [notMem_support_iff.mp fun h' => hx (hsupp H (hs H (mem_coe.1 hH)) x h'),
              notMem_support_iff.mp fun h' => hx (hsupp H' (hs H' (mem_coe.1 w837062)) x h')]
    _ = (2 ^ (e + 1) + 1) ^ #M := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ e := ⟨_, rfl⟩
        rw [pow_succ, ← hq, show (2 : ℤ) ^ e = (q : ℤ) by rw [hq]; push_cast; rfl]
        omega
    _ ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := Nat.pow_le_pow_right (Nat.succ_pos _) hM

private theorem v159485 (e m : ℕ) : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ (e + 2) ^ (m + 2) := by
  have h1 : 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 2) := by
    show 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 1 + 1)
    rw [pow_succ]
    have := @Nat.one_le_two_pow (e + 1)
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = (e + 1) ^ m := ⟨_, rfl⟩
  have h2 : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) ≤ 2 ^ ((e + 2) * P) := by
    rw [hP]; exact (Nat.pow_le_pow_left h1 _).trans (le_of_eq (pow_mul 2 (e + 2) ((e + 1) ^ m)).symm)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (e + 2) ^ m := ⟨_, rfl⟩
  have hPQ : P ≤ Q := by rw [hP, hQ]; exact Nat.pow_le_pow_left (by omega) m
  have w780938 : m * e ≤ P := by have := w903233 e m; omega
  have w354342 : (e + 2) * P + m * e ≤ (e + 2) ^ (m + 2) := by
    rw [pow_add, ← hQ]
    nlinarith [Nat.mul_le_mul_right ((e + 2) ^ 2) hPQ, Nat.zero_le (P * e ^ 2), Nat.zero_le (P * e)]
  calc (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ ((e + 2) * P) * 2 ^ (m * e) :=
        Nat.mul_le_mul h2 Nat.lt_two_pow_self.le
    _ = 2 ^ ((e + 2) * P + m * e) := by rw [pow_add]
    _ ≤ 2 ^ (e + 2) ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) w354342

theorem w684976 : w838012 := by
  intro e m K _ _ U R hR hU
  set T := (w603358 e m).toFinset with hT
  have hsub : ((Fintype.piFinset U).filter fun u => w536890 e u) ⊆
      (T.filter fun H => H ≠ 0).biUnion fun H => (Fintype.piFinset U).filter fun u => aeval u H = 0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨H, w152520, w528251, w774246⟩ := hu.2
    rw [Finset.mem_biUnion]
    refine ⟨H, Finset.mem_filter.mpr ⟨?_, w152520⟩, Finset.mem_filter.mpr ⟨hu.1, w774246⟩⟩
    rw [hT, Set.Finite.mem_toFinset]
    exact w528251
  have hle : #((Fintype.piFinset U).filter fun u => w536890 e u) * R ≤
      #T * (m * e) * #(Fintype.piFinset U) := by
    calc #((Fintype.piFinset U).filter fun u => w536890 e u) * R
        ≤ (∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0)) * R :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _H ∈ T.filter (fun H => H ≠ 0), m * e * #(Fintype.piFinset U) := by
          refine Finset.sum_le_sum fun H hH => ?_
          rw [Finset.mem_filter, hT, Set.Finite.mem_toFinset] at hH
          exact w262656 H hH.2 hH.1.1 U R hR hU
      _ ≤ #T * (m * e * #(Fintype.piFinset U)) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = #T * (m * e) * #(Fintype.piFinset U) := by ring
  have w236722 : #T ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) :=
    w979340 e m T fun H hH => by rwa [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hH
  have hD := hle.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ w236722).trans (v159485 e m)))
  exact_mod_cast hD

end w387988.w898504.w363232
