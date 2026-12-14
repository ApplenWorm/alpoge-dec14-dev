import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w172676

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v182645 (p : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) :
    ∃ (t : ℕ) (c' : Fin t → K) (z' : Fin t → Fin p → K), (∀ a, c' a ∈ O) ∧ (∀ a i, z' a i ∈ O) ∧
      ∑ a, c a • w172914 L p (z a) = ∑ a, c' a • w172914 L p (z' a) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ e.symm, z ∘ e.symm, fun a => hc _, fun a i => hz _ _, ?_⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp

theorem w355837 (p m : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin m → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e i, z a e i ∈ O) :
    w818004 L p m (O : Set K)
      (∑ a, c a • (PiTensorProduct.tprod K fun e => w172914 L p (z a e) : w187923 L K p m)) := by
  let eq := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ eq.symm, z ∘ eq.symm, fun a => hc _, fun a e i => hz _ _ _, ?_⟩
  exact Fintype.sum_equiv eq _ _ fun x => by simp

theorem v030442 (p m : ℕ) (O : ValuationSubring K) (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K)
    (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) (d : K) (hd : d ∈ O) :
    w818004 L p m (O : Set K)
      (d • (PiTensorProduct.tprod K fun _ : Fin m => ∑ a, c a • w172914 L p (z a) :
        w187923 L K p m)) := by
  classical
  have h := (PiTensorProduct.tprod (s := fun _ : Fin m => ⋀[K]^p (Ω[K⁄L])) K).map_sum
    (fun _ a => c a • w172914 L p (z a))
  rw [h, Finset.smul_sum]
  have h2 : ∀ r : Fin m → Fin t,
      d • (PiTensorProduct.tprod K fun e => c (r e) • w172914 L p (z (r e)) : w187923 L K p m) =
        (d * ∏ e, c (r e)) •
        (PiTensorProduct.tprod K fun e => w172914 L p (z (r e)) : w187923 L K p m) := by
    intro r
    rw [MultilinearMap.map_smul_univ, smul_smul]
  simp_rw [h2]
  exact w355837 (L := L) p m O (fun r : Fin m → Fin t => d * ∏ e, c (r e)) (fun r e => z (r e))
    (fun r => mul_mem hd (prod_mem fun e _ => hc (r e))) fun r e i => hz _ _

theorem w628129 (u ε : K) (hu : u ≠ 0) (hε : ε ≠ 0) (k : ℤ) :
    (u ^ k * ε)⁻¹ • KaehlerDifferential.D L K (u ^ k * ε) =
      (k : K) • (u⁻¹ • KaehlerDifferential.D L K u) + ε⁻¹ • KaehlerDifferential.D L K ε := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul K]
  simp only [smul_add, smul_smul]
  rw [add_comm]
  congr 2
  · rw [zpow_sub_one₀ hu]; field_simp
  · field_simp

theorem w891493 (p : ℕ) (O : ValuationSubring K) (u : K) (w204069 : u ∈ O) (hu : u ≠ 0)
    (k : Fin p → ℤ) (ε : Fin p → K) (hε : ∀ i, ε i ∈ O) (hε' : ∀ i, (ε i)⁻¹ ∈ O) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a i, z a i ∈ O) ∧
      u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
        (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)) = ∑ a, c a • w172914 L p (z a) := by
  classical
  set D := KaehlerDifferential.D L K
  let s : (Fin p → Bool) → Fin p → K := fun r i => if r i then (k i : K) else (ε i)⁻¹
  let n : (Fin p → Bool) → ℕ := fun r => (Finset.univ.filter fun i => r i = true).card
  let w476996 : (Fin p → Bool) → Fin p → K := fun r i => if r i then u else ε i
  let C : (Fin p → Bool) → K := fun r => if n r ≤ 1 then (∏ i, s r i) * (u * u⁻¹ ^ n r) else 0
  have hg : ∀ r : Fin p → Bool, (exteriorPower.ιMulti K p fun i =>
      (if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))) =
        ((∏ i, s r i) * u⁻¹ ^ n r) • w172914 L p (w476996 r) := by
    intro r
    have : (fun i => if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) =
        fun i => (s r i * if r i then u⁻¹ else 1) • D (w476996 r i) := by
      funext i
      by_cases h : r i <;> simp [s, w476996, h, smul_smul]
    have w728137 : (∏ x, if r x = true then u⁻¹ else (1 : K)) = u⁻¹ ^ n r := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_mul_distrib, w728137]
    rfl
  have hsum : u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) =
      ∑ r, C r • w172914 L p (w476996 r) := by
    have w573381 : (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) = fun i => ∑ b : Bool,
        (if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) := by
      funext i; simp
    have hm := (exteriorPower.ιMulti K p (M := Ω[K⁄L])).toMultilinearMap.map_sum
      (fun i (b : Bool) => if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))
    rw [w573381]
    erw [hm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    erw [hg r]
    rw [smul_smul]
    simp only [C]
    split_ifs with h1
    · congr 1; ring
    · rw [zero_smul]
      have : 1 < (Finset.univ.filter fun i => r i = true).card := by simp only [n] at h1; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h0 : w172914 L p (w476996 r) = 0 :=
        (exteriorPower.ιMulti K p).map_eq_zero_of_eq (fun i => D (w476996 r i))
          (by simp [w476996, hi, hj]) hij
      rw [h0, smul_zero]
  refine v182645 (L := L) p O C w476996 (fun r => ?_) (fun r i => ?_) |>.imp fun t h => ?_
  · simp only [C]
    split_ifs with h1
    · refine mul_mem (prod_mem fun i _ => ?_) ?_
      · simp only [s]; split_ifs
        exacts [intCast_mem _ _, hε' i]
      · interval_cases (n r)
        · simpa using w204069
        · simp [hu]
    · exact zero_mem _
  · simp only [w476996]; split_ifs
    exacts [w204069, hε i]
  · obtain ⟨c, z, h1, h2, h3⟩ := h
    exact ⟨c, z, h1, h2, hsum.trans h3⟩

end w172676

theorem w172676 : w651519 := by
  intro L K _ _ _ p m O u c w hd hw hc
  classical
  have hu : u ≠ 0 := hd.1.1
  have hvu : O.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  choose k hk using fun i => hd.2 (w i) (hw i)
  set ε : Fin p → K := fun i => w i / u ^ k i
  have w294612 : ∀ i, O.valuation (ε i) = 1 := fun i => by
    simp only [ε]; rw [map_div₀, map_zpow₀, hk i, div_self (zpow_ne_zero _ hvu)]
  have w355820 : ∀ i, ε i ∈ O := fun i => (O.valuation_le_one_iff _).1 (w294612 i).le
  have w995090 : ∀ i, (ε i)⁻¹ ∈ O := fun i =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, w294612 i, inv_one])
  have hε0 : ∀ i, ε i ≠ 0 := fun i => div_ne_zero (hw i) (zpow_ne_zero _ hu)
  have w793083 : ∀ i, w i = u ^ k i * ε i := fun i => by
    simp only [ε]; rw [mul_div_cancel₀ _ (zpow_ne_zero _ hu)]
  have w204069 : u ∈ O := (O.valuation_le_one_iff _).1 hd.1.v277543.le
  obtain ⟨t, c', z, hc', hz, hsum⟩ := w172676.w891493 (L := L) p O u w204069 hu k ε w355820 w995090
  have w924089 : c / u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))]
    exact hc
  have key := w172676.v030442 (L := L) p m O t c' z hc' hz _ w924089
  rw [← hsum] at key
  convert key using 1
  set v : Fin p → Ω[K⁄L] := fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
    (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)
  have hwv : w172914 L p w = (∏ i, w i) • exteriorPower.ιMulti K p v := by
    rw [← AlternatingMap.map_smul_univ]
    unfold w172914
    congr 1
    funext i
    simp only [v]
    rw [← w172676.w628129 u (ε i) hu (hε0 i) (k i), ← w793083 i, smul_smul, mul_inv_cancel₀ (hw i),
      one_smul]
  have w462571 : ∀ (a : K) (x : ⋀[K]^p (Ω[K⁄L])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • x : w187923 L K p m) =
        a ^ m • (PiTensorProduct.tprod K fun _ : Fin m => x : w187923 L K p m) := by
    intro a x
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold v440608
  rw [hwv, w462571, w462571, smul_smul, smul_smul]
  congr 1
  have h1 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw i
  field_simp

end w439130.w633140
