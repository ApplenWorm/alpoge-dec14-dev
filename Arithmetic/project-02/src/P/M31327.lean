import P.M22478

namespace w439130.v240138.w814978
open w563048.V IsLocalRing Polynomial w150982

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem w491206 {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem w504071 {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem w314917 (hU : w652623 W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [w504071, w504071, ← map_inv₀, hU, _root_.map_eq_zero]

theorem w347846 {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem v563462 {T : Set (v005280 L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : v005280 L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, w382937⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have w308026 : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [w347846 _ w308026, ha, ← w347846 _ w308026, ← map_div₀, V'.above, w347846 _ a0]
  exact w382937 V' h'

theorem w116410 {R R' : Subring K} (h : R ≤ R') : w163803 R φ ≤ w163803 R' φ := fun _ hy =>
  w832222.2 (v631924 (w095858 h subset_rfl) (w832222.1 hy))

theorem w876982 (hφ : φ ∈ U) (hB : w163803 W.toSubring φ ≤ U'.toSubring) (h : ¬ v807956 W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (w918562 hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [w523590 K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ w163803 (⊤ : Subring K) φ ↔ ∀ Q : v921748 K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : v921748 K L, (∀ y ∈ v807956 W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ w163803 (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : v921748 K L, Q.1 φ ≤ 1 → w163803 W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (w116410 le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := v927822 (den W U φ) ((v926655 (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : v807956 W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := w876982 hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (w708705 Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem w759696 (hU : w652623 W U) (ci : w037300 W f⁻¹ = w037300 W f) (hf : Transcendental K f) (m : ¬ w492574 K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ w492574 K U φ ∧ w037300 W f = w037300 W φ ∧ ∀ T, v807956 W f T = v807956 W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := v918387 W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem w960851 (hx : x ∈ v807956 W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ v807956 W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, w866426 (sub_mem (one_mem _) hx) this⟩

end w439130.v240138.w814978
