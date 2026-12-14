import P.M56032
import P.M16563
import Mathlib.Algebra.MvPolynomial.Funext

open MvPolynomial w439130.V.w052580

namespace w439130.w772194

namespace w830981

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w265585 {κ : Type} (g : κ → K) (j : κ) : w685947 k g (g j) :=
  fun _ _ => ⟨j, le_rfl⟩

theorem w408093 {κ : Type} [Nonempty κ] (g : κ → K) : w685947 k g 0 :=
  fun _ _ => ⟨Classical.arbitrary κ, by simp⟩

theorem w060488 [Infinite k] {m : ℕ} {P : MvPolynomial (Fin m) k} (hP : P ≠ 0) :
    ∃ c : Fin m → k, eval c P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (MvPolynomial.funext fun c => by simpa using h c)

theorem w878586 {m : ℕ} (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) (P : MvPolynomial (Fin m) k) (u : Fin m → K)
    (c : Fin m → k)
    (hu : ∀ j, O.valuation (u j - algebraMap k K (c j)) < 1) (hP : aeval u P = 0) :
    eval c P = 0 := by
  let ι : k →+* O := (algebraMap k K).codRestrict O hO
  have hc : ∀ j, O.valuation (algebraMap k K (c j)) ≤ 1 := fun j => O.valuation_le_one ⟨_, hO (c j)⟩
  have hmem : ∀ j, u j ∈ O := fun j => by
    apply O.mem_of_valuation_le_one
    have h := Valuation.map_add O.valuation (u j - algebraMap k K (c j)) (algebraMap k K (c j))
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hu j).le (hc j))
  let x : Fin m → O := fun j => ⟨u j, hmem j⟩
  have h0 : eval₂ ι x P = 0 := by
    apply Subtype.val_injective
    change O.subtype (eval₂ ι x P) = O.subtype 0
    rw [MvPolynomial.eval₂_comp_left, map_zero]
    exact hP
  let r := IsLocalRing.residue O
  have hx : ∀ j, r (ι (c j)) = r (x j) := by
    intro j
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact hu j
  have h1 : (r.comp ι) (eval c P) = 0 := by
    change (r.comp ι) (eval₂ (RingHom.id k) c P) = 0
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    have : (r.comp ι) ∘ c = r ∘ x := funext hx
    rw [this, ← MvPolynomial.eval₂_comp_left, h0, map_zero]
  exact (map_eq_zero_iff _ (r.comp ι).injective).mp h1


theorem w465852 {σ : Type} {φ : MvPolynomial σ k} {m : ℕ}
    (hφ : φ.IsHomogeneous m)
    (c : K) (x : σ → K) : aeval (c • x) φ = c ^ m * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i ∈ d.support, d i = m := by
    have h := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem w570294 [CharZero k] {ι : Type} {n m : ℕ} (hK : w502629 k K n) (hnm : n < m)
    (z : ι → K)
    (w : Fin (m + 1) → K) (hw : ∀ j, w j ∈ Submodule.span k (Set.range z))
    (hd : ∀ i, w685947 k w (z i)) :
    ∃ w' : Fin m → K, (∀ j, w' j ∈ Submodule.span k (Set.range z)) ∧ ∀ i, w685947 k w' (z i) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_cases hT : w (Fin.last m) = 0
  · refine ⟨w ∘ Fin.castSucc, fun j => hw _, fun i => w685947.trans (fun l => ?_) (hd i)⟩
    induction l using Fin.lastCases with
    | last => rw [hT]; exact w408093 _
    | cast j => exact w265585 (w ∘ Fin.castSucc) j
  set T := w (Fin.last m) with w954161
  let u : Fin m → K := fun j => w (Fin.castSucc j) / T
  have w578199 : ¬ AlgebraicIndependent k u := by
    intro hu
    obtain ⟨s, hs⟩ := hK
    have h := hu.cardinalMk_le_trdeg
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le] at h
    omega
  obtain ⟨P, hP0, hP⟩ : ∃ P : MvPolynomial (Fin m) k, P ≠ 0 ∧ aeval u P = 0 := by
    rw [algebraicIndependent_iff] at w578199
    push Not at w578199
    obtain ⟨P, h1, h2⟩ := w578199
    exact ⟨P, h2, h1⟩
  obtain ⟨c, hc⟩ := w060488 hP0
  let w' : Fin m → K := fun j => w (Fin.castSucc j) - c j • T
  have w164312 : w685947 k w' T := by
    intro O hO
    by_contra hlt
    push Not at hlt
    apply hc
    refine w878586 O hO P u c (fun j => ?_) hP
    have w933533 : 0 < O.valuation T := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hT)
    have e : u j - algebraMap k K (c j) = w' j / T := by
      simp only [u, w', Algebra.smul_def]
      field_simp
    rw [e, map_div₀, div_lt_one₀ w933533]
    exact hlt j
  refine ⟨w', fun j => Submodule.sub_mem _ (hw _) (Submodule.smul_mem _ _ (hw _)),
    fun i => w685947.trans (fun l => ?_) (hd i)⟩
  induction l using Fin.lastCases with
  | last => exact w164312
  | cast j =>
    intro O hO
    obtain ⟨w271445, hj0⟩ := w164312 O hO
    have w251034 : O.valuation (c j • T) ≤ O.valuation T := by
      rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO (c j)⟩)
    have e : w (Fin.castSucc j) = w' j + c j • T := by simp [w']
    have hsum : O.valuation (w (Fin.castSucc j)) ≤
        max (O.valuation (w' j)) (O.valuation (c j • T)) := by
      rw [e]
      exact Valuation.map_add _ _ _
    rcases le_total (O.valuation (w' j)) (O.valuation T) with h | h
    · exact ⟨w271445, hsum.trans (max_le (h.trans hj0) (w251034.trans hj0))⟩
    · exact ⟨j, hsum.trans (max_le le_rfl (w251034.trans h))⟩

theorem w272307 [CharZero k] {ι : Type} {n : ℕ} (hK : w502629 k K n) (z : ι → K) (m : ℕ)
    (hm : n + 1 ≤ m) :
    (∃ w : Fin m → K, (∀ j, w j ∈ Submodule.span k (Set.range z)) ∧ ∀ i, w685947 k w (z i)) →
      ∃ w : Fin (n + 1) → K, (∀ j, w j ∈ Submodule.span k (Set.range z)) ∧
        ∀ i, w685947 k w (z i) := by
  induction m, hm using Nat.le_induction with
  | base => exact id
  | succ m hm ih =>
    rintro ⟨w, hw, hd⟩
    exact ih (w570294 (n := n) (m := m) hK (by omega) z w hw hd)

theorem w326798 {n : ℕ} (ζ : Fin (n + 1) → K) (h0 : ζ 0 ≠ 0) (f : K) (hf : w685947 k ζ f) :
    IsIntegral (Algebra.adjoin k (Set.range fun i : Fin n => ζ i.succ / ζ 0)) (f / ζ 0) := by
  set A := Algebra.adjoin k (Set.range fun i : Fin n => ζ i.succ / ζ 0)
  obtain ⟨d, H, -, hH, heq⟩ := hf.w854409
  have hmem : ∀ j, (ζ 0)⁻¹ * ζ j ∈ A := by
    intro j
    induction j using Fin.cases with
    | zero => rw [inv_mul_cancel₀ h0]; exact A.one_mem
    | succ i => exact Algebra.subset_adjoin ⟨i, by simp [div_eq_inv_mul]⟩
  let ζ' : Fin (n + 1) → A := fun j => ⟨(ζ 0)⁻¹ * ζ j, hmem j⟩
  have key : ∀ r : Fin d, algebraMap A K (aeval ζ' (H r)) * (f / ζ 0) ^ (r : ℕ) =
      (ζ 0)⁻¹ ^ d * (aeval ζ (H r) * f ^ (r : ℕ)) := by
    intro r
    have e1 : algebraMap A K (aeval ζ' (H r)) = (ζ 0)⁻¹ ^ (d - r) * aeval ζ (H r) := by
      rw [← w465852 (hH r)]
      change A.val (aeval ζ' (H r)) = _
      rw [MvPolynomial.comp_aeval_apply]
      rfl
    rw [e1, div_eq_mul_inv, mul_pow, ← pow_sub_mul_pow (ζ 0)⁻¹ r.isLt.le]
    ring
  refine ⟨Polynomial.X ^ d + ∑ r : Fin d, Polynomial.C (aeval ζ' (H r)) * Polynomial.X ^ (r : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  have hs : ∑ r : Fin d, aeval ζ (H r) * f ^ (r : ℕ) =
      ∑ r ∈ Finset.range d, aeval ζ (H r) * f ^ r :=
    (Finset.sum_range fun r => aeval ζ (H r) * f ^ r).symm
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, key, ← Finset.mul_sum, hs]
  linear_combination (ζ 0)⁻¹ ^ d * heq

theorem w486912 {ι : Type} {n : ℕ} (hK : w502629 k K n) (z : ι → K)
    (a : ι)
    (ha : z a ≠ 0) (hgen : IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤)
    (ζ : Fin (n + 1) → K) (h0 : ζ 0 ≠ 0) (hd : ∀ i, w685947 k ζ (z i)) :
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) := by
  set ξ : Fin n → K := fun i => ζ i.succ / ζ 0
  let L := IntermediateField.adjoin k (Set.range ξ)
  have halg : ∀ i, IsAlgebraic L (z i / ζ 0) := fun i =>
    IntermediateField.isAlgebraic_adjoin_iff.mpr (w326798 ζ h0 (z i) (hd i)).isAlgebraic
  have w502249 : ∀ i, IsAlgebraic L (z i / z a) := by
    intro i
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (div_ne_zero ha h0)) (halg a) ?_
    have e : z a / ζ 0 * (z i / z a) = z i / ζ 0 := by field_simp
    rw [e]
    exact halg i
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun x => ?_⟩
    have hle : IntermediateField.adjoin k (Set.range fun i => z i / z a) ≤
        (algebraicClosure L K).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.mpr (w502249 i)
    rw [hgen] at hle
    exact mem_algebraicClosure_iff.mp (hle IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ξ)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hL
  obtain ⟨s, hs⟩ := hK
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k ξ hs.cardinalMk_eq_trdeg.le

end w830981

open w830981 in
theorem w903644 : w365929 := by
  intro k K ι _ _ _ _ _ n z a hK ha hgen
  let e := Fintype.equivFin ι
  have hstart : ∃ w : Fin (Fintype.card ι + (n + 1)) → K,
      (∀ j, w j ∈ Submodule.span k (Set.range z)) ∧ ∀ i, w685947 k w (z i) := by
    refine ⟨Fin.append (z ∘ e.symm) 0, fun j => ?_, fun i => ?_⟩
    · induction j using Fin.addCases with
      | left j => rw [Fin.append_left]; exact Submodule.subset_span ⟨_, rfl⟩
      | right j => rw [Fin.append_right]; exact Submodule.zero_mem _
    · have h := w265585 (k := k) (Fin.append (z ∘ e.symm) 0) (Fin.castAdd (n + 1) (e i))
      simpa using h
  obtain ⟨w, hw, hd⟩ := w272307 hK z _ (Nat.le_add_left _ _) hstart
  obtain ⟨j, hj⟩ := hd a ⊤ fun _ => ValuationSubring.mem_top _
  have w192477 : w j ≠ 0 := by
    intro h
    rw [h, map_zero] at hj
    exact ha ((Valuation.zero_iff _).mp (le_antisymm hj zero_le))
  have hd' : ∀ i, w685947 k (w ∘ Equiv.swap 0 j) (z i) := fun i O hO => by
    obtain ⟨l, hl⟩ := hd i O hO
    exact ⟨Equiv.swap 0 j l, by simpa using hl⟩
  have h0 : (w ∘ Equiv.swap 0 j) 0 ≠ 0 := by simpa using w192477
  exact ⟨w ∘ Equiv.swap 0 j, fun l => hw _, h0,
    w486912 hK z a ha hgen _ h0 hd', hd'⟩

end w439130.w772194
