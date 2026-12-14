import P.M69038
import P.M66226

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField w740347.w196953.J

theorem v222264 (w102785 : w803620.w866873) (w107538 : w803620.w951829) : w803620.w938007 := by
  intro k L _ _ _ _ fg σ _ _ z D hz O i π D' w573381 hπ hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hO, -, -, up, -⟩ := w102785 k L fg σ O z i w573381
  have keep : ∀ a, ∀ x ∈ O, D' a x ∈ O := by
    intro a x hx
    refine w107538 k L fg σ O _ i ((D' a).restrictScalars ℤ) (up π hπ) (by rwa [Function.update_self]) ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩) _
    · show D' a (algebraMap k L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O
    · show D' a (Function.update z i π b) ∈ O
      rw [hD.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O
  obtain ⟨w837908, w553975, un⟩ := hπ
  obtain ⟨e, ε, w873955, w337609⟩ := v236714 O hO.1 w553975 un (hz.tb.1.ne_zero i) w573381.2.1
  obtain ⟨ε0, w097148, w376380⟩ := w457840 O w873955
  have w906446 : ∀ a, D' a π = if a = i then 1 else 0 := fun a => by
    have h := hD.dual a i
    rwa [Function.update_self] at h
  have s1 : O.valuation (π * (D' i ε * ε⁻¹)) < 1 := small O w553975 (mul_mem (keep i ε w097148) w376380)
  have w770960 : D' i (z i) = (((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹)) * ε * π ^ e := by
    rw [w337609, w634321, w906446, if_pos rfl]
    field_simp
  refine ⟨⟨e + 1, e.succ_pos, ?_⟩, fun S _ _ φ w Δ lo hc hw hΔ j f => ?_⟩
  · have e1 : w707046 D' z = D' i (z i) := w180734 _ i fun a b c => by
      have h := hD.dual a b
      rwa [Function.update_of_ne c] at h
    have e2 : w707046 D' z * π / z i - ((e + 1 : ℕ) : L) = π * (D' i ε * ε⁻¹) := by
      rw [e1, w770960, w337609]
      field_simp
      ring
    rw [e2]
    exact s1
  · have := hD.tb.isAlgebraic_field
    have ch : ∀ x, D j.1 x = D' j.1 x + D j.1 π * D' i x := by
      intro x
      have h1 : ∀ b, D j.1 (Function.update z i π b) = (if j.1 = b then 1 else 0) + if b = i then D j.1 π else 0 := by
        intro b
        by_cases c : b = i
        · rw [c, Function.update_self, if_neg j.2, if_pos rfl, zero_add]
        · rw [Function.update_of_ne c, hz.dual, if_neg c, add_zero]
      have h2 : D j.1 x = ∑ b, D j.1 (Function.update z i π b) * D' b x :=
        v113546 (du := hD.dual) (j := AlgHom.id k L) (D j.1) x
      rw [h2]
      simp [h1, add_mul, Finset.sum_add_distrib]
    have v1 : O.valuation ((e + 1 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap k L)]
      exact w154774 O hO.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)
    obtain ⟨w512593, -, w623856⟩ := w457840 O ((O.valuation.map_add_eq_of_lt_left (s1.trans_eq v1.symm)).trans v1)
    have h3 := ch (z i)
    rw [hz.dual, if_neg j.2, w770960] at h3
    generalize ((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹) = η at h3 w512593 w623856
    rw [w337609, w634321, w906446, if_neg j.2] at h3
    have h4 : D j.1 π = π * (-D' j.1 ε * ε⁻¹ * η⁻¹) := by
      have h5 : (π * D' j.1 ε + D j.1 π * η * ε) * π ^ e = 0 := by linear_combination -h3
      have w911673 := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero e w837908)
      field_simp
      linear_combination w911673
    have s2 : O.valuation (D j.1 π) < 1 := by
      rw [h4]
      exact small O w553975 (mul_mem (mul_mem (neg_mem (keep _ ε w097148)) w376380) w623856)
    have w374330 : ∀ x ∈ O, D j.1 x ∈ O := fun x hx => by
      rw [ch]
      exact add_mem (keep _ x hx) (mul_mem ((O.valuation_le_one_iff _).1 s2.le) (keep _ x hx))
    refine ⟨w374330 f f.2, v200859 O (D j.1) (Δ j) φ lo w374330 w553975 un s2 (fun j => z j.1) w hΔ.tb hc hw (fun b => ?_) f⟩
    rw [hz.dual, hΔ.dual]
    by_cases c : j = b
    · exact Or.inr ⟨if_pos (congrArg Subtype.val c), if_pos c⟩
    · exact Or.inl ⟨if_neg fun h => c (Subtype.ext h), if_neg c⟩

end w803620.w695254
