module

public import P.M95185

@[expose] public section

namespace w387988.w514921

open Polynomial

private lemma w825482 {ι : Type*} (s : Multiset ι) (φ : ι → ℂ) :
    ‖(s.map φ).prod‖ = (s.map fun i => ‖φ i‖).prod := by
  simpa [Multiset.map_map] using map_multiset_prod (normHom : ℂ →*₀ ℝ) (s.map φ)

private lemma w133483 (α β : ℂ) :
    ‖α - β‖ ≤ 2 * max 1 ‖α‖ * max 1 ‖β‖ := by
  have h1 : 1 ≤ max 1 ‖α‖ := le_max_left _ _
  have h2 : 1 ≤ max 1 ‖β‖ := le_max_left _ _
  calc ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le α β
    _ ≤ max 1 ‖α‖ + max 1 ‖β‖ := add_le_add (le_max_right _ _) (le_max_right _ _)
    _ ≤ 2 * max 1 ‖α‖ * max 1 ‖β‖ := by nlinarith

private theorem w035628 (f : ℂ[X]) (hpos : 0 < f.natDegree) :
    ‖f.discr‖ ≤ 2 ^ (f.natDegree * (f.natDegree - 1)) *
      f.mahlerMeasure ^ (2 * (f.natDegree - 1)) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, f.natDegree = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hpos)
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = k + 1 := by rw [← hk, hsplit.natDegree_eq_card_roots]
  set m : ℂ → ℝ := fun z => max 1 ‖z‖ with hm
  have hm1 : ∀ z, 1 ≤ m z := fun z => le_max_left _ _
  set P := (f.roots.map m).prod with hP
  have hP0 : 0 < P := Multiset.prod_pos fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    exact one_pos.trans_le (hm1 z)
  have hderiv : ∀ α ∈ f.roots, f.derivative.eval α =
      f.leadingCoeff * ((f.roots.erase α).map (α - ·)).prod := fun α hα => by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [derivative_C_mul, eval_C_mul, eval_multiset_prod_X_sub_C_derivative hα]
  have hres := resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (natDegree_derivative_le f) hsplit
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.1 hpos), Multiset.map_congr rfl hderiv,
    Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, hk,
    Nat.add_sub_cancel] at hres
  have hnorm : ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * k) *
      (f.roots.map fun α => ((f.roots.erase α).map fun β => ‖α - β‖).prod).prod := by
    have h := congrArg norm hres
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      w825482] at h
    refine mul_left_cancel₀ (norm_ne_zero_iff.2 ha) (h.trans ?_)
    ring
  have hinner : ∀ α ∈ f.roots, ((f.roots.erase α).map fun β => ‖α - β‖).prod ≤
      2 ^ k * m α ^ k * (P / m α) := fun α hα => by
    have w152759 : m α ≠ 0 := (one_pos.trans_le (hm1 α)).ne'
    have w335417 : ((f.roots.erase α).map m).prod = P / m α := by
      rw [hP, ← Multiset.prod_map_erase hα, mul_div_cancel_left₀ _ w152759]
    have w439582 : Multiset.card (f.roots.erase α) = k := by
      rw [Multiset.card_erase_of_mem hα, hcard]
      rfl
    calc ((f.roots.erase α).map fun β => ‖α - β‖).prod
        ≤ ((f.roots.erase α).map fun β => 2 * m α * m β).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
            fun β _ => w133483 α β
      _ = 2 ^ k * m α ^ k * (P / m α) := by
          rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const',
            Multiset.prod_replicate, Multiset.map_const', Multiset.prod_replicate, w439582,
            w335417]
  have w728137 : (f.roots.map fun α => ((f.roots.erase α).map fun β => ‖α - β‖).prod).prod ≤
      2 ^ ((k + 1) * k) * P ^ (2 * k) := by
    have w201631 : ∀ α ∈ f.roots, 0 ≤ ((f.roots.erase α).map fun β => ‖α - β‖).prod :=
      fun α _ => Multiset.prod_nonneg fun x hx => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hx
        exact norm_nonneg _
    refine (Multiset.prod_map_le_prod_map₀ _ _ w201631 hinner).trans_eq ?_
    rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_div, Multiset.map_const',
      Multiset.prod_replicate, Multiset.prod_map_pow, Multiset.map_const',
      Multiset.prod_replicate, hcard, ← hP]
    field_simp
    ring
  rw [hnorm, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← hm, ← hP, hk, Nat.add_sub_cancel,
    mul_pow]
  calc ‖f.leadingCoeff‖ ^ (2 * k) *
        (f.roots.map fun α => ((f.roots.erase α).map fun β => ‖α - β‖).prod).prod
      ≤ ‖f.leadingCoeff‖ ^ (2 * k) * (2 ^ ((k + 1) * k) * P ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left w728137 (by positivity)
    _ = 2 ^ ((k + 1) * k) * (‖f.leadingCoeff‖ ^ (2 * k) * P ^ (2 * k)) := by ring

private lemma w240948 {g : ℤ[X]} (hpos : 0 < g.natDegree) :
    (g.map (Int.castRingHom ℂ)).discr = (g.discr : ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hn : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective hinj g
  have hlc : (g.map (Int.castRingHom ℂ)).leadingCoeff = (g.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective hinj g
  have h := resultant_deriv (f := g.map (Int.castRingHom ℂ))
    (natDegree_pos_iff_degree_pos.1 (hn ▸ hpos))
  rw [derivative_map, hn, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.1 hpos), hlc] at h
  have w262404 : (g.leadingCoeff : ℂ) ≠ 0 :=
    Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hpos))
  simp only [map_mul, map_pow, map_neg, map_one, eq_intCast] at h
  exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) w262404) h).symm

theorem w603515 : w827589 := by
  intro g hg
  set f := g.map (Int.castRingHom ℂ)
  have hM : 1 ≤ f.mahlerMeasure := one_le_mahlerMeasure_of_ne_zero (ne_zero_of_natDegree_gt hg)
  have hn : f.natDegree = g.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hr : (0 : ℝ) ≤ (g.natDegree : ℝ) - 1 := by
    rw [sub_nonneg, Nat.one_le_cast]
    exact hg
  rcases eq_or_ne g.discr 0 with hd | hd
  · rw [hd, Int.cast_zero, abs_zero, Real.log_zero]
    have h1 := Real.log_nonneg hM
    have h2 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    have h3 : (0 : ℝ) ≤ g.natDegree := Nat.cast_nonneg _
    exact add_nonneg (mul_nonneg (mul_nonneg h3 hr) h2) (mul_nonneg (by linarith) h1)
  have hbound := w035628 f (hn ▸ hg)
  rw [w240948 hg, Complex.norm_intCast, hn] at hbound
  calc Real.log |(g.discr : ℝ)|
      ≤ Real.log (2 ^ (g.natDegree * (g.natDegree - 1)) *
          f.mahlerMeasure ^ (2 * (g.natDegree - 1))) :=
        Real.log_le_log (by positivity) hbound
    _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast [Nat.cast_sub hg]
        ring

end w387988.w514921
