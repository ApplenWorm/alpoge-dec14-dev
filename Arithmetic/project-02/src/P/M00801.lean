import P.M69557

noncomputable section
namespace w439130.v240138.w235301
open IsLocalRing Polynomial

theorem v893886 {L : Type} [Field L] (U : ValuationSubring L) (x : L) :
    U.valuation x < 1 ↔ x ∈ U ∧ (x = 0 ∨ x⁻¹ ∉ U) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h0 : U.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← U.valuation_le_one_iff x, ← U.valuation_le_one_iff x⁻¹, map_inv₀]
  simp only [hx, false_or]
  constructor
  · intro h
    exact ⟨h.le, fun h' => absurd h (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h'))⟩
  · rintro ⟨h, h'⟩
    exact lt_of_le_of_ne h fun e => h' (by rw [e, inv_one])

theorem w656795 {L E Γ : Type} [Field L] [Field E] [LinearOrderedCommGroupWithZero Γ] (A : ValuationSubring L)
    (φ : A →+* E) (hφ : ∀ a : A, (a : L)⁻¹ ∉ A → φ a = 0) (v : Valuation E Γ) :
    ∃ U : ValuationSubring L, ∀ x, (x ∈ U ↔ ∃ h : x ∈ A, v (φ ⟨x, h⟩) ≤ 1) ∧
      (U.valuation x < 1 ↔ ∃ h : x ∈ A, v (φ ⟨x, h⟩) < 1) := by
  have inv : ∀ x (hx : x ∈ A) (hx' : x⁻¹ ∈ A), x ≠ 0 → φ ⟨x, hx⟩ * φ ⟨x⁻¹, hx'⟩ = 1 := by
    intro x hx hx' x0
    rw [← map_mul, ← map_one φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ x0)
  let S : Subring L :=
    { carrier := {x | ∃ h : x ∈ A, v (φ ⟨x, h⟩) ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, ?_⟩
        have : φ ⟨x * y, mul_mem hx hy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
        rw [this, map_mul]; exact mul_le_one' hx' hy'
      one_mem' := ⟨A.one_mem, by
        rw [show (⟨1, A.one_mem⟩ : A) = 1 from rfl, map_one, map_one]⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, ?_⟩
        have : φ ⟨x + y, add_mem hx hy⟩ = φ ⟨x, hx⟩ + φ ⟨y, hy⟩ := map_add φ ⟨x, hx⟩ ⟨y, hy⟩
        rw [this]; exact v.map_add_le hx' hy'
      zero_mem' := ⟨A.zero_mem, by
        rw [show (⟨0, A.zero_mem⟩ : A) = 0 from rfl, map_zero, map_zero]; exact zero_le⟩
      neg_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨neg_mem hx, ?_⟩
        have : φ ⟨-x, neg_mem hx⟩ = -φ ⟨x, hx⟩ := map_neg φ ⟨x, hx⟩
        rw [this, Valuation.map_neg]; exact hx' }
  have z : ∀ h : (0 : L) ∈ A, φ ⟨0, h⟩ = 0 := fun _ => map_zero φ
  refine ⟨{ toSubring := S, mem_or_inv_mem' := fun x => ?_ }, fun x => ⟨Iff.rfl, ?_⟩⟩
  · by_cases hx : x ∈ A
    · by_cases hx' : x⁻¹ ∈ A
      · rcases eq_or_ne x 0 with rfl | x0
        · exact .inl ⟨hx, by rw [z, map_zero]; exact zero_le⟩
        rcases le_total (v (φ ⟨x, hx⟩)) 1 with h | h
        · exact .inl ⟨hx, h⟩
        · refine .inr ⟨hx', ?_⟩
          have e := congrArg v (inv x hx hx' x0)
          rw [map_mul, map_one] at e
          rw [eq_inv_of_mul_eq_one_right e]; exact inv_le_one_of_one_le₀ h
      · exact .inl ⟨hx, by rw [hφ ⟨x, hx⟩ hx', map_zero]; exact zero_le⟩
    · have hi : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx
      exact .inr ⟨hi, by rw [hφ ⟨x⁻¹, hi⟩ (by simpa using hx), map_zero]; exact zero_le⟩
  · rw [v893886]
    constructor
    · rintro ⟨⟨hx, w573381⟩, h0 | hi⟩
      · subst h0; exact ⟨hx, by rw [z, map_zero]; exact zero_lt_one⟩
      · refine ⟨hx, ?_⟩
        by_cases hx' : x⁻¹ ∈ A
        · have x0 : x ≠ 0 := by
            rintro rfl; exact hi ⟨hx', by simp only [inv_zero]; rw [z, map_zero]; exact zero_le⟩
          have e := congrArg v (inv x hx hx' x0)
          rw [map_mul, map_one] at e
          have a0 : v (φ ⟨x, hx⟩) ≠ 0 := left_ne_zero_of_mul_eq_one e
          rcases lt_or_ge (v (φ ⟨x, hx⟩)) 1 with h | h
          · exact h
          · exact absurd ⟨hx', by rw [eq_inv_of_mul_eq_one_right e]; exact inv_le_one_of_one_le₀ h⟩ hi
        · rw [hφ ⟨x, hx⟩ hx', map_zero]; exact zero_lt_one
    · rintro ⟨hx, w573381⟩
      refine ⟨⟨hx, w573381.le⟩, ?_⟩
      rcases eq_or_ne x 0 with h0 | x0
      · exact .inl h0
      refine .inr fun ⟨hx', hv'⟩ => ?_
      have e := congrArg v (inv x hx hx' x0)
      rw [map_mul, map_one] at e
      have a0 : v (φ ⟨x, hx⟩) ≠ 0 := left_ne_zero_of_mul_eq_one e
      rw [eq_inv_of_mul_eq_one_right e] at hv'
      exact absurd w573381 (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 a0)).1 hv'))

theorem w619227 {K : Type} [Field K] (W : ValuationSubring K) (P : W[X]) (hP : P.Monic) (a : K)
    (ha : aeval a P = 0) : a ∈ W := by
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨P, hP, ha⟩ : IsIntegral W a)
  exact b.2

theorem w663901 {K : Type} [Field K] [IsAlgClosed K] (W : ValuationSubring K) :
    IsAlgClosed (ResidueField W) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  have hl : p ∈ lifts (residue W) := (lifts_iff_coeff_lifts p).2 fun n => residue_surjective (p.coeff n)
  obtain ⟨P, hPp, w513159, w022361⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hd : (P.map W.subtype).degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.1 (by rw [w022361.natDegree_map, w513159]; exact hi.natDegree_pos)).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
  have w437021 : a ∈ W := w619227 W P w022361 a (by
    rw [aeval_def, show algebraMap W K = W.subtype from rfl, ← eval_map]; exact ha)
  have e : W.subtype (P.eval ⟨a, w437021⟩) = (P.map W.subtype).eval a := by rw [eval_map, ← eval₂_hom]; rfl
  have h0 : P.eval ⟨a, w437021⟩ = 0 := Subtype.ext (e.trans ha)
  refine ⟨residue W ⟨a, w437021⟩, ?_⟩
  rw [← hPp, eval_map, eval₂_hom, h0, map_zero]

theorem w029526 {K : Type} [Field K] [CharZero K] (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) :
    CharZero (ResidueField W) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  have hu : IsUnit (n : W) := by
    refine .of_mul_eq_one ⟨(((n : ℚ)⁻¹ : ℚ) : K), hW _⟩ (Subtype.ext ?_)
    simp [Nat.cast_ne_zero.2 h0]
  rw [← map_natCast (residue W)] at hn
  exact ((mem_maximalIdeal _).1 ((residue_eq_zero_iff _).1 hn)) hu

end w439130.v240138.w235301
