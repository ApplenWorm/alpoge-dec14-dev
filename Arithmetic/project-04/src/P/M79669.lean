import P.M85888
import P.M11848

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

section w071471
variable {F : Type} [Field F] [NumberField F]

theorem w260594 (x : 𝓞 F) : w370835 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold w370835
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem w758090 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem w212190 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    w370835 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * w370835 (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [w260594, w758090]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, w260594]

theorem w000796 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem w326891 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := w000796 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have w911673 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem w593080 (hL : w287648) : w168457 (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [v023688]

theorem w788719 (hL : w287648) (x : 𝓞 F) (k : ℕ) : w168457 (x ^ k) ≤ k * w168457 x := by
  induction k with
  | zero => simpa using w593080 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem w729565 (hL : w287648) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    w168457 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * w168457 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w593080 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, w788719 hL (u a) (k a)]

theorem w448381 (hM : w093795) (hL : w287648) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      w168457 u ≤ w627752 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      w370835 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * w627752 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w970660 : 0 ≤ w627752 F := by linarith [w421693 F]
  have w679236 : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 w679236
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 w679236
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have w038255 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, w459517, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (w627752 F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : w168457 u ≤ w627752 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold w168457
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (w627752 F) * t) :=
          Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp w970660) w038255) hh)
      _ = w627752 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have w217862 : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 w459517
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 w217862
  have w108786 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact w108786 (by rw [hm, Ideal.mul_bot])
  have w194011 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : w370835 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [w260594, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 w194011).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, w194011, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * w168457 u ≤ finrank ℚ F * w627752 F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * w168457 u
        ≤ (finrank ℚ F : ℝ) * (w627752 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith

end w071471

theorem w455887 : w881934 := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w970660 : 0 ≤ w627752 F := by linarith [w421693 F]
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (w357961.w560388.w574028.w179394 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have w313145 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh w160814 hm0 w424745 using fun j => w448381 hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have w477261 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [w477261, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have w771466 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ w370835 y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (w313145 j)) _
    rw [w260594]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (w313145 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have w463900 : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [w463900]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * w627752 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (w424745 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * w627752 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * w627752 F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w326891 hr) (mul_nonneg hd.le w970660)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : w370835 y ≤ finrank ℚ F * w168457 y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (w729565 hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * w168457 (u j) ≤
        (ex r j : ℝ) * (w627752 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have w308160 : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (w313145 j))
      calc (k j : ℝ) * w168457 (u j)
          ≤ k j * (w627752 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg w970660 (div_nonneg w308160 hd.le))
    have hq : w370835 y / finrank ℚ F ≤ w168457 y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * w168457 (u j)
        ≤ ∑ j, (ex r j : ℝ) * (w627752 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * w627752 F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * w627752 F + w370835 y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast w326891 hr) w970660)
            (div_le_div_of_nonneg_right w771466 hd.le)
      _ ≤ w168457 y + (r : ℝ) ^ 4 * w627752 F := by push_cast; linarith
  · have hpr := w212190 u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [w260594 y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [w160814 j]; linarith) (by linarith)

end w439130.F
