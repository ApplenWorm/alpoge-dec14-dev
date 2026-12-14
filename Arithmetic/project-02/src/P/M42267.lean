import P.M29478

noncomputable section
namespace w439130.v240138.w235301
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem w542386 {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := w563048.V.w827145 (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem w503447 (V : v005280 L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.v040221 (∑ i ∈ s, f i) = ∑ i ∈ s, V.v040221 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.w156057⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.w315292 h0 h1, h2]⟩

theorem v336223 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem w956531 [IsAlgClosed K] (V : v005280 L W) {x : L} (x0 : x ≠ 0) {ci w391106 : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L w391106) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have w725074 : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L w391106) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L w391106) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq w725074 (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (w391106 / ci) (Nat.succ_pos m)
  refine ⟨b, v336223 (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem v080867 [IsAlgClosed K] [w563048.V.w523590 K L] [IsAlgClosed (ResidueField W)] (V : v005280 L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.w641148
  have w592256 := w875304 V ht
  have := w563048.V.w275895 w592256
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := w542386 w592256 (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have w713276 : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => w592256 ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have w107972 : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have w190203 : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := w885394 V ht (q i) w190203
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨w674330, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := w713276 _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q w674330) * x ^ w674330 ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, w173450⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ w674330 ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q w674330) * x ^ w674330) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase w674330,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q w674330) * x ^ w674330) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at w173450; exact h1 w173450
  obtain ⟨ci, w498911, hci⟩ := w107972 w674330 h1
  obtain ⟨w391106, w571729, hcj⟩ := w107972 j hj0
  rw [hci, hcj] at w173450
  rcases lt_or_gt_of_ne hji with h | h
  · exact w956531 V x0 w498911 h w173450.symm
  · exact w956531 V x0 w571729 h w173450

theorem w518229 [IsAlgClosed K] [w563048.V.w523590 K L] [IsAlgClosed (ResidueField W)] (V : v005280 L W) {t : L}
    (ht : w492574 K V.V t) (s : Finset V.v760515)
    (hs : LinearIndependent (ResidueField W)⟮V.v040221 t⟯ fun i : s => (i : V.v760515))
    (l : V.v760515 → L) (hl : ∀ y, l y ∈ V.V ∧ V.v040221 (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have w592256 := w875304 V ht
  have hτ := (w786641 V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 w802658
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := w542386 w592256 s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have w190203 : q i0 ≠ 0 := fun e => by
    have := hq i0 w802658
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => w592256 ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, w674330, hi1, n, hn⟩ := v517720 (W := W) s' q ⟨i0, w802658, w190203⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (w345017 V ht.1 (p i)).1 (hl i).1
  have w881007 : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have w418967 := (w503447 V s' _ hmem).2
  rw [w881007, V.w156057] at w418967
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.v040221 t)) ((p i).map (residue W)) •
      (i : V.v760515) = 0 := by
    rw [w418967]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.w574632 (w345017 V ht.1 (p i)).1 (hl i).1, (w345017 V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.v760515) (hs s' _ h0 w674330 hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p w674330).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem v688623 [IsAlgClosed K] [w563048.V.w523590 K L] [IsAlgClosed (ResidueField W)] (V : v005280 L W) :
    w563048.V.w523590 (ResidueField W) V.v760515 := by
  obtain ⟨t, ht⟩ := V.w641148
  have := w563048.V.w275895 (w875304 V ht)
  choose l w239942 w667311 using V.w032077
  refine ⟨⟨V.v040221 t, (w786641 V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (w518229 V ht s hs l fun y => ⟨w239942 y, w667311 y⟩).fintype_card_le_finrank
  simpa using this

end w439130.v240138.w235301
