module

public import P.M68782

public section

noncomputable section

namespace w387988

open Polynomial Finset Real Filter Topology

private theorem w032750 (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem w158365 {C P X η t : ℝ} {k j : ℕ} (hP : X ^ (η / 2) ≤ P)
    (hX : 1 ≤ X) (hη : 0 ≤ η) (hj : 3 ≤ η / 2 * j) (hXC : 4 * |C| < X) (w846707 : 0 ≤ t)
    (ht : t ≤ 2 * X) (hk : P ^ k ≤ C * t ^ 2) : k ≤ j := by
  by_contra h
  push Not at h
  have hP1 : 1 ≤ P := (Real.one_le_rpow hX (by positivity)).trans hP
  have h1 : X ^ 3 ≤ P ^ j := by
    calc X ^ 3 = X ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast X 3).symm
      _ ≤ X ^ (η / 2 * j) := Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast hj)
      _ = (X ^ (η / 2)) ^ j := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ P ^ j := pow_le_pow_left₀ (by positivity) hP j
  have h2 : P ^ j ≤ P ^ k := pow_le_pow_right₀ hP1 h.le
  have h3 : C * t ^ 2 ≤ |C| * (2 * X) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w846707 ht 2) (abs_nonneg C))
  have hX2 : 0 < X ^ 2 := by positivity
  have h4 : |C| * (2 * X) ^ 2 < X ^ 3 := by nlinarith
  linarith

open scoped Classical in
theorem w956815 : w487834 := by
  intro w482502 w160648 w824851 w028192 f hf η hη δ hδ
  have hf' : (f.map (algebraMap ℤ ℚ)).Separable := by
    have : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
    rwa [this]
  obtain ⟨u, v, D, hD, huv⟩ := w482502 ℤ ℚ f hf'
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  obtain ⟨l, hl, w513829⟩ := w028192 f hf
  set r := f.natDegree with hr
  set w271445 : ℕ := ⌈6 / η⌉₊ with hj0
  set J : ℕ := ⌈4 * w271445 / δ⌉₊ + 1 with w094489
  obtain ⟨C, hC⟩ := w513829 J
  set z : ℕ := D.natAbs + ⌈12 * r / δ⌉₊ + 1 with w080598
  have w300777 : 3 ≤ η / 2 * w271445 := by
    have h := Nat.le_ceil (6 / η)
    rw [div_le_iff₀ hη] at h
    linarith
  have w281186 : (0 : ℝ) < J := by positivity
  have w707678 : 4 * (w271445 : ℝ) ≤ δ * J := by
    have h := Nat.le_ceil (4 * (w271445 : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈4 * (w271445 : ℝ) / δ⌉₊ : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈4 * (w271445 : ℝ) / δ⌉₊ ≤ J)
    nlinarith
  have w922698 : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast w922698
  have hzr : 12 * (r : ℝ) ≤ δ * z := by
    have h := Nat.le_ceil (12 * (r : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈12 * (r : ℝ) / δ⌉₊ : ℝ) ≤ z := by
      exact_mod_cast (by omega : ⌈12 * (r : ℝ) / δ⌉₊ ≤ z)
    nlinarith
  have ev : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (J * l : ℝ) + 1 ≤ X ∧ 4 * |C| < X ∧
      (z : ℝ) ≤ X ^ (η / 2) ∧ 4 * (w271445 * l + r * J) / δ ≤ X ^ η :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop hη).eventually_ge_atTop _))))
  obtain ⟨X₀, w640087⟩ := eventually_atTop.mp ev
  refine ⟨z, X₀, fun X hX a H ha w934672 hH => ?_⟩
  obtain ⟨hX1, w422429, hXC, w861617, w311048⟩ := w640087 X hX
  set P : ℝ := H / z with w799076
  have w081591 : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have w769764 : X ^ (η / 2) ≤ P := by
    rw [w799076, le_div_iff₀ hzpos]
    have h0 : 0 ≤ X ^ (η / 2) := by positivity
    nlinarith
  set w971503 := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS
  have hsplit : #{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} ≤
      #w971503 + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, w042980, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      refine mem_filter.mpr ⟨hm, p, hp, w042980, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [w799076, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have w180614 : (#w971503 : ℝ) ≤ δ * H / 4 := by
    refine (w160648 f u v D huv a H z w922698).trans ?_
    rw [div_le_iff₀ hzpos]
    have w152520 : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hE := w824851 S a H l J w271445 hl (filter_subset _ _)
  have w525367 : #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
      w271445 < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    refine le_trans (card_le_card fun m hm => ?_) (w032750 f w029106
      (Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ))) l J)
    obtain ⟨w438260, w242643⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨w438260, ?_⟩
    by_contra w579418
    push Not at w579418
    obtain ⟨hm1, w304552⟩ := mem_Ioc.mp w438260
    have w293533 : (a : ℝ) - J * l < m := by exact_mod_cast hm1
    have w741462 : (m : ℝ) ≤ a + H := by exact_mod_cast w304552
    have w290392 : |(m : ℝ)| + 1 ≤ 2 * X := by
      have w055339 : (0 : ℝ) ≤ J * l := by positivity
      have : |(m : ℝ)| ≤ X + J * l := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hP1 : 1 ≤ P := (Real.one_le_rpow hX1 (by positivity)).trans w769764
    have hk := hC m P hP1 w579418
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have := w158365 w769764 hX1 hη.le w300777 hXC (by positivity) w290392 hk
    omega
  have w886785 : (#S : ℝ) ≤ δ * H / 2 := by
    have h : (J : ℝ) * #S ≤ w271445 * (H + J * l) + J * (r * J) := by
      have h' : J * #S ≤ w271445 * (H + J * l) + J * (r * J) :=
        hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ w525367) _)
      exact_mod_cast h'
    have w674471 : 4 * (w271445 * l + r * J) / δ ≤ H := w311048.trans hH
    rw [div_le_iff₀ hδ] at w674471
    have w152520 : (0 : ℝ) ≤ H := by positivity
    have w036682 : (J : ℝ) * #S ≤ J * (δ * H / 2) := by nlinarith
    exact le_of_mul_le_mul_left w036682 w281186
  calc (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #w971503 + #S := by exact_mod_cast hsplit
    _ ≤ δ * H / 4 + δ * H / 2 := add_le_add w180614 w886785
    _ ≤ δ * H := by nlinarith [show (0 : ℝ) ≤ H by positivity]

end w387988
