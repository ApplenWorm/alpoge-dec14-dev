import P.M76444

noncomputable section

namespace w439130.w893729.v425721.w077348

open w902588 IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem v044886 (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, w986238⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, w779527⟩ := Finset.exists_mem_eq_sup B hB w
    rw [w986238, w779527, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem w914642 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, v044886 w hmul, w914642 w h1 hmul A n, pow_succ]

omit [Field K] in
theorem w927875 (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : w034418.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem w738520 (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem w034009 {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem w641552 {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : v359570.v479243 ⟨Ω, i, w691979 b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, w445233⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [w445233]
    exact le_ciSup (f := fun a : A => (w691979 b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem w119042 [CharZero K] {β : Valuation K ℝ≥0} (hβ : w072862 β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem v756821 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : w034418.size w (A ^ m) = w034418.size w A ^ m := by
  have a1 := w738520 w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [w914642 w h1 hmul]
    exact one_le_pow₀ a1
  rw [w927875 w _ hP, w927875 w A a1, w914642 w h1 hmul]

theorem w147872 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    w034418.size w (A ^ m * B) = w034418.size w A ^ m * w034418.size w B := by
  have a1 := w738520 w h1 hA
  have w747348 := w738520 w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [v044886 w hmul, w914642 w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) w747348
  rw [w927875 w _ hP, w927875 w A a1, w927875 w B w747348, v044886 w hmul, w914642 w h1 hmul]

omit [Field K] in
theorem w325991 (w : K → ℝ≥0) (A : Finset K) : 0 < (w034418.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ w034418.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem w649511 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (w034418.size w (A ^ m)) = m * Real.log (w034418.size w A) := by
  rw [v756821 w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem w974129 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (w034418.size w (A ^ m * B)) =
      m * Real.log (w034418.size w A) + Real.log (w034418.size w B) := by
  rw [w147872 w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (w325991 w A).ne') (w325991 w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem w245796 (hM : w338152) (hB : v696127 L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    v114827 fun b : w267866 L τ => Real.log (w034418.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : w267866 L τ => Real.log (w034418.size (fun a => b.1 (i a)) A)) =
      fun b : w267866 L τ => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ A) := by
    funext b
    rw [w641552 i b.1 A ⟨1, hA⟩, w927875 _ A (w738520 _ (by simp) hA)]
  rw [e]
  exact hs

theorem w412812 (hA : w900823) (hB : v696127 L τ) (c : ℝ) {φ ψ : w267866 L τ → ℝ} (hφ : v114827 φ)
    (hψ : v114827 ψ) : v463997 (fun b => c * φ b + ψ b) = c * v463997 φ + v463997 ψ := by
  have w878357 := hA.mean L Ω τ hB
  have hs : v114827 (c • φ) := w878357.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, w878357.w327158.add _ _ hs hψ, w878357.w327158.smul c φ hφ]

theorem w064075 (hA : w900823) (hB : v696127 L τ) (c : ℝ) {φ : w267866 L τ → ℝ} (hφ : v114827 φ) :
    v463997 (fun b => c * φ b) = c * v463997 φ :=
  (hA.mean L Ω τ hB).w327158.smul c φ hφ

end Base

end w439130.w893729.v425721.w077348

namespace w439130.w893729.v425721

open w902588 IntermediateField w077348
open scoped NNReal Pointwise Classical

theorem w430125 : w184368 := by
  rintro hA hD - hM K _ _ _ S T H m w385406 ⟨s, hs, hs0⟩ ⟨t, ht, w846707⟩ halg w850081
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ w846707), ?_⟩
    intro β hβ x hx
    have key := hdom β (w119042 hβ)
    have w247127 : β 1 = 1 := map_one β
    have w965897 : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have w459056 : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [v044886 _ w965897, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [v044886 _ w965897, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := w738520 _ w247127 (w034009 hs hs0)
    have w119855 : 1 ≤ H.sup β := w738520 _ w247127 w385406
    have w415429 : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have w188036 : w034418.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [w927875 _ _ (by rw [v044886 _ w965897, w914642 _ w247127 w965897]; exact one_le_mul (one_le_pow₀ hS1) w119855),
          v044886 _ w965897, w914642 _ w247127 w965897, w459056]
      have w900349 : ((β t)⁻¹ * T.sup β) ^ m ≤ w034418.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← w914642 _ w247127 w965897]
        exact le_sup_right
      have w957407 : (β t)⁻¹ * T.sup β ≤ w034418.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← w188036]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have w713276 : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, w385406⟩)
    obtain ⟨z, hz, w337609⟩ := Finset.exists_mem_eq_sup _ w713276 β
    refine ⟨z, hz, ?_⟩
    rw [← w337609, v044886 _ w965897, w914642 _ w247127 w965897, w914642 _ w247127 w965897]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← w914642 _ w247127 w965897]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have w247127 : ∀ b : w267866 L τ, b.1 (i 1) = 1 := fun b => by simp
    have w965897 : ∀ (b : w267866 L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := w034009 hs hs0
    have hT' := w034009 ht w846707
    have w459056 := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht w846707).2
    have hcmp := w850081 L Ω τ hB i
    rw [w459056, eT] at hcmp
    have w188036 : w034418.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * w034418.ht L τ i ({s⁻¹} * S) + w034418.ht L τ i H := by
      unfold w034418.ht
      rw [← w412812 hA hB _ (w245796 hM hB i hS') (w245796 hM hB i w385406)]
      congr 1
      funext b
      exact w974129 _ (w247127 b) (w965897 b) hS' w385406 m
    have w240417 : w034418.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * w034418.ht L τ i ({t⁻¹} * T) := by
      unfold w034418.ht
      rw [← w064075 hA hB _ (w245796 hM hB i hT')]
      congr 1
      funext b
      exact w649511 _ (w247127 b) (w965897 b) hT' m
    rw [w188036, w240417]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end w439130.w893729.v425721
