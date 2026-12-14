import P.M85888

noncomputable section
namespace w439130.F
open NumberField Module

section aux
variable {K : Type} [Field K] [NumberField K]

private lemma w316466 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _

private lemma w435836 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r

private lemma w347873 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using w435836 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1))
        hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (w316466 w _) (w435836 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (w316466 w _) (w435836 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (w316466 w _)
          (pow_nonneg (le_max_of_le_left (w316466 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)

end aux

section aux2
variable {K : Type} [Field K] [NumberField K]

private lemma w378968 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩

private lemma w308895 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) :
    max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (w316466 w _) (w435836 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact w347873 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)

end aux2

section aux3
variable {K : Type} [Field K] [NumberField K]

private lemma w055455 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with w414730
  have w906234 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at w906234; exact hc w906234
  obtain ⟨n, hn, g, hg⟩ := w378968 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow w906234 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have w982931 : (c : K) ≠ 0 := by exact_mod_cast hc
  have w333139 : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero w333139 (pow_ne_zero _ w982931)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (w316466 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ w982931, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, w308895 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.mulSupport_finite hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have w291209 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have w762611 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have w173639 : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have w475223 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ w475223), ← hgq, ← w173639, ← map_pow (Algebra.norm ℚ) (c : K) n,
        ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ w982931)]
  rw [hq] at hP
  push_cast at hP
  have w773064 : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg w773064 (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp

end aux3

theorem w558565 : w912693 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * w351061.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold w351061.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have w109820 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have w906234 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at w906234; exact hc w906234
  have w280082 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have w291209 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have w510055 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff w280082.ne']; exact w055455 a c hc
  rw [Real.log_mul hinf.ne' (by rw [w510055]; exact (div_pos w291209 w280082).ne'), w510055,
    Real.log_div w291209.ne' w280082.ne', w109820]
  unfold w370835
  ring

end w439130.F
