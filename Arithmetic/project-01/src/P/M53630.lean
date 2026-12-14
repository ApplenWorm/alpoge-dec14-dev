import P.M11232

set_option autoImplicit false

noncomputable section

open Set w803620

namespace w675311.K
namespace w851666
variable {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} [IsDiscreteValuationRing O] {π : K}

theorem w553964 (h : w369767 O π) {a : K} (ha : a ∈ O) (a0 : a ≠ 0) : ∃ n : ℕ, (O.valuation a < 1 → n ≠ 0) ∧
    ∀ δ : Derivation k K K, w746031 δ O univ → δ a / a - n * (δ π / π) ∈ O := by
  have ir : Irreducible (⟨π, (O.valuation_le_one_iff π).1 h.2.1.le⟩ : O) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (Ideal.ext fun b => by
      rw [O.valuation_lt_one_iff, Ideal.mem_span_singleton']
      refine ⟨fun m => ((O.valuation_le_iff _ _).1 (h.2.2 b m)).imp fun c e => Subtype.ext e, fun ⟨c, e⟩ => ?_⟩
      exact ((O.valuation_le_iff _ _).2 ⟨c, congrArg Subtype.val e⟩).trans_lt h.2.1)
  obtain ⟨n, ε, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, ha⟩ : O)) (fun z => a0 (congrArg Subtype.val z)) ir
  obtain rfl : a = (ε : O) * π ^ n := congrArg Subtype.val e
  refine ⟨n, fun m z => ?_, fun δ hδ => ?_⟩
  · rw [z, pow_zero, mul_one, O.valuation_unit] at m
    exact m.false
  · have i : ((ε⁻¹ : Oˣ) : O) = ((ε : O) : K)⁻¹ := eq_inv_of_mul_eq_one_left (congrArg Subtype.val ε.inv_mul)
    have e0 := left_ne_zero_of_mul a0
    have p0 := h.1
    convert O.mul_mem _ _ (hδ _ trivial ε.1.2) (ε⁻¹).1.2 using 1
    rw [i, Derivation.leibniz, Derivation.leibniz_pow]
    rcases n with _ | n
    · simp [div_eq_mul_inv]
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      ring

theorem all (h : w369767 O π) {δ : Derivation k K K} (hδ : w746031 δ O univ) {b : K} (hb : b ∈ O) (hp : b * (δ π / π) ∈ O) (a : K) :
    b * δ a / a ∈ O := by
  have t : ∀ a ∈ O, b * δ a / a ∈ O := fun a ha => by
    by_cases a0 : a = 0
    · rw [a0, div_zero]; exact O.zero_mem
    obtain ⟨n, -, e⟩ := w553964 (k := k) h ha a0
    convert O.add_mem _ _ (O.mul_mem _ _ hb (e δ hδ)) (O.mul_mem _ _ (natCast_mem O n) hp) using 1
    ring
  rcases O.mem_or_inv_mem a with m | m
  · exact t a m
  · by_cases a0 : a = 0
    · exact t a (a0 ▸ O.zero_mem)
    convert O.neg_mem _ (t _ m) using 1
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
end w851666

open w851666 in
theorem w585994 : w914356 → w647378 := by
  intro o k K _ _ _ _ fg σ _ _ O u i D π w269440 w357546 un j
  obtain ⟨⟨w726233, w628036⟩, m, -, up, -⟩ := o.w102785 k K fg σ O u i w269440
  have p0 := un.1
  have p1 := (O.valuation_le_one_iff π).1 un.2.1.le
  have u0 : u i ≠ 0 := w269440.1.1.ne_zero i
  obtain ⟨e, e0, he⟩ := w553964 (k := k) un (m i) u0
  have e1 : (e : K) ≠ 0 ∧ (e : K)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact ⟨(map_ne_zero _).2 (Nat.cast_ne_zero.2 (e0 w269440.2.1)), w628036 _⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation k K K, ∀ a, δ a = (if j = i then u i / π else 1) * D j a := 
    ⟨(if j = i then u i / π else 1) • D j, fun _ => rfl⟩
  have w374330 : ∀ c ∈ O, c * δ π ∈ O → w746031 (c • δ :) O univ := fun c hc h =>
    o.w107538 k K fg σ O _ i ((c • δ).restrictScalars ℤ) (up π un) (by rwa [Function.update_self]) (by
      rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩) -
      · exact ((c • δ).map_algebraMap a).symm ▸ O.zero_mem
      by_cases b : l = i
      · rw [b, Function.update_self]; exact h
      · rw [Function.update_of_ne b]
        refine O.mul_mem _ (δ (u l)) hc ?_
        rw [hδ, w357546.dual]
        by_cases b' : j = l
        · simp [b', b, O.one_mem]
        · simp [b', O.zero_mem])
  have du : δ (u i) / u i = (if j = i then 1 else 0) / π := by
    rw [hδ, w357546.dual]
    split_ifs
    · field_simp
    · simp
  have s : δ π ∈ O := by
    by_contra n
    have s0 : δ π ≠ 0 := fun z => n (z ▸ O.zero_mem)
    have s1 := (O.mem_or_inv_mem _).resolve_left n
    have v : O.valuation (δ π)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
    obtain ⟨c, hc⟩ := (O.valuation_le_iff _ _).1 (un.2.2 _ v)
    have := he _ (w374330 _ s1 (by rw [inv_mul_cancel₀ s0]; exact O.one_mem))
    rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc, du, inv_mul_cancel₀ s0, ← hc] at this
    have t : (if j = i then 1 else 0 : K) ∈ O := by split_ifs; exacts [O.one_mem, O.zero_mem]
    have : π⁻¹ ∈ O := by
      convert O.mul_mem _ _ e1.2 (sub_mem (O.mul_mem _ _ c.2 t) this) using 1
      have := e1.1
      field_simp
      ring
    have := (O.valuation_le_one_iff _).2 this
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 p0))] at this
    exact un.2.1.not_ge this
  have w456038 := w374330 1 O.one_mem (by rwa [one_mul])
  rw [one_smul] at w456038
  refine fun a => ⟨?_, fun h => hδ a ▸ w456038 a trivial h⟩
  by_cases b : j = i
  · convert all un w456038 p1 (by rwa [mul_div_cancel₀ _ p0]) a using 2
    rw [hδ, ite_eq_left b, ite_eq_left b]
    field_simp
  · have := he δ w456038
    rw [du, ite_eq_right b, zero_div, zero_sub] at this
    convert all un w456038 O.one_mem (by
      convert O.mul_mem _ _ e1.2 (O.neg_mem _ this) using 1
      rw [neg_neg, inv_mul_cancel_left₀ e1.1, one_mul]) a using 2
    rw [hδ, ite_eq_right b, ite_eq_right b, one_mul, one_mul]

end w675311.K
