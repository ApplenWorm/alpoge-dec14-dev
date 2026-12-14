import P.M99866

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959 w439130.F

namespace w240435

variable {F : Type} [Field F] [NumberField F]

theorem w774299 : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem w231143 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : w168457 x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold w168457
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem w069697 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ w168457 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold w168457
  exact Real.log_le_log hpos ((w881864 w _).trans (le_max_right _ _))

theorem w243097 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = w370835 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold w370835
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem w934737 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem v307693 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem w354538 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end w240435

open w240435 in
theorem w962433 : w240435 := by
  classical
  intro w475662 w230033 F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have w912555 := (w230033 F y y).2.2.2.2.2.1 hy
  have w595136 : 0 ≤ w370835 y := w912555.1
  have w970660 : 1 ≤ w627752 F := w774299
  set g : InfinitePlace F → ℝ := fun w => (w370835 y / finrank ℚ F - Real.log (w (y : F))) / r with w697879
  have w840286 : ∀ w : InfinitePlace F, (r : ℝ) * g w = w370835 y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [w697879]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (w370835 y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [w697879]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, w934737, w243097 y hy]
    have : (finrank ℚ F : ℝ) * (w370835 y / finrank ℚ F) = w370835 y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (w627752 F + g w) = finrank ℚ F * w627752 F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (w627752 F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * w627752 F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, w934737, hg, add_zero]
  have w728137 : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, w396909, hζ⟩ := w475662 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) w728137
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast w396909
  have w744207 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ w627752 F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (w627752 F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [w744207 w])
  have hsplit : w370835 ζ = finrank ℚ F * w627752 F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (w627752 F + g w)) := by
    rw [← w243097 ζ w396909, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have w931515 : w370835 ζ ≤ finrank ℚ F * w627752 F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have w348452 : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (w627752 F + g w')) ≤
        Real.log (w (ζ : F)) - (w627752 F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (w627752 F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := v307693 w
    have hneg : Real.log (w (ζ : F)) - (w627752 F + g w) ≤ 0 := by linarith [w744207 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (w627752 F + g w)) ≤ Real.log (w (ζ : F)) - (w627752 F + g w) := by
      nlinarith
    linarith
  have w143865 : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 w396909
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have w182318 : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 w143865
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ w182318)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have w328243 : 0 ≤ w168457 y - w370835 y / finrank ℚ F := by
    have : w370835 y / finrank ℚ F ≤ w168457 y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact w912555.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 w143865
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact w931515
  · refine w231143 (add_nonneg (div_nonneg w595136 hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have w232765 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log w232765]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (w744207 w) hr'.le
    rw [mul_add, w840286 w] at h1
    linarith
  · refine w231143 (add_nonneg (div_nonneg w328243 hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have w007650 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have w232765 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have w673516 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [w354538, hk]
    have w609077 : Real.log (w (α : F)) = w370835 ζ - Real.log (w (ζ : F)) := by
      unfold w370835
      rw [← w673516, Real.log_mul w007650.ne' w232765.ne']
      ring
    have w731111 : -g w ≤ (w168457 y - w370835 y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ w168457 y := w069697 y hy w
      have h3 : -g w = (Real.log (w (y : F)) - w370835 y / finrank ℚ F) / r := by
        simp only [w697879]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp w007650).1 ?_
    have := w348452 w
    rw [w609077, hsplit]
    linarith

end w439130.w000119
