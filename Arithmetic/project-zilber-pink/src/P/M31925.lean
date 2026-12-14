module
public import P.M19553
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

section Helpers

variable {g : ℕ}

private def w878286 (n : ℕ) (t : Fin g → ZMod n) : Fin g → ℤ := fun j => ((t j).val : ℤ)

private def w353766 (n : ℕ) (s : Fin g → ℤ) : Fin g → ZMod n := fun j => (s j : ZMod n)

private lemma w735390 (n : ℕ) [NeZero n] (t : Fin g → ZMod n) :
    w353766 n (w878286 n t) = t := by
  funext j
  simp [w353766, w878286]

private lemma w636538 (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s k : Fin g → ℤ) : w330729 n τ (s + (n : ℤ) • k) = w330729 n τ s := by
  funext z
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : (Fin g → ℂ) → ℂ := fun w =>
    exp (Real.pi * I * n * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * n * (w ⬝ᵥ z))
  change ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + (((s + (n : ℤ) • k) j : ℤ) : ℂ) / n) =
    ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + ((s j : ℤ) : ℂ) / n)
  rw [← (Equiv.addRight k).tsum_eq (fun m : Fin g → ℤ => T (fun j => (m j : ℂ) + (s j : ℂ) / n))]
  congr 1
  funext m
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma w685188 (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Fin g → ℤ) : w330729 n τ (w878286 n (w353766 n s)) = w330729 n τ s := by
  have : NeZero n := ⟨hn.ne'⟩
  have h : s = w878286 n (w353766 n s) + (n : ℤ) • fun j => s j / n := by
    funext j
    simp only [w878286, w353766, ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (s j) n).symm
  conv_rhs => rw [h]
  rw [w636538 n hn]

private def w048654 (a b : ℕ) (s : Fin g → ℤ) : Fin g → ℤ :=
  fun j => round ((a : ℝ) * s j / (a + b))

private lemma w892086 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s : Fin g → ℤ) (j : Fin g) :
    |((w048654 a b s j : ℤ) : ℝ) / a - (((s - w048654 a b s) j : ℤ) : ℝ) / b| ≤
      1 / (2 * ((a * b : ℝ) / (a + b))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set x : ℝ := (a : ℝ) * s j / (a + b) with hx
  have hu : ((w048654 a b s j : ℤ) : ℝ) = ((round x : ℤ) : ℝ) := rfl
  have key : ((w048654 a b s j : ℤ) : ℝ) / a - (((s - w048654 a b s) j : ℤ) : ℝ) / b =
      ((a + b) / (a * b)) * (((round x : ℤ) : ℝ) - x) := by
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hu, hx]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  calc (a + b) / (a * b) * |x - ((round x : ℤ) : ℝ)| ≤ (a + b) / (a * b) * (1 / 2) := by
        gcongr
        exact abs_sub_round x
    _ = 1 / (2 * ((a * b : ℝ) / (a + b))) := by
        field_simp

private lemma w586495 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) :
    ‖w307526 a b τ u v d‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)))) := by
  set w : Fin g → ℝ := fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b) with hw
  have hwc : (fun j => (d j : ℂ) + (u j : ℂ) / a - (v j : ℂ) / b) = fun j => ((w j : ℝ) : ℂ) := by
    funext j
    simp only [hw]
    push_cast
    ring
  have w588651 : ((fun j => ((w j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((w j : ℝ) : ℂ)).im =
      w ⬝ᵥ τ.map Complex.im *ᵥ w := by
    simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_mul_ofReal]
  have hκ : (Real.pi : ℂ) * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) =
      I * ((Real.pi * ((a * b : ℝ) / (a + b)) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold w307526
  dsimp only
  rw [hwc, Complex.norm_exp]
  congr 1
  rw [hκ, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, w588651]

private lemma w502885 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) :
    ‖w307526 a b τ u v 0‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (u j : ℝ) / a - (v j : ℝ) / b) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (u j : ℝ) / a - (v j : ℝ) / b))) := by
  rw [w586495]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]

private lemma w896244 {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (hc : Summable fun d => ‖c d‖) (Φ : S → ℂ) :
    ∑' d, c d * Φ (cls d) = ∑ t, (∑' d, if cls d = t then c d else 0) * Φ t := by
  have hs : ∀ t, Summable fun d => if cls d = t then c d else 0 := fun t =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have h1 : ∀ d, c d * Φ (cls d) = ∑ t, (if cls d = t then c d else 0) * Φ t := by
    intro d
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun t _ => (hs t).mul_right (Φ t)]
  exact Finset.sum_congr rfl fun t _ => Summable.tsum_mul_right (Φ t) (hs t)

private lemma w527148 {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (t : S) (h0 : cls 0 = t)
    (hc : Summable fun d => ‖c d‖)
    (hdom : 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ < ‖c 0‖) :
    ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ <
      ‖∑' d, if cls d = t then c d else 0‖ := by
  set R : ℝ := ∑' d, if d = 0 then (0 : ℝ) else ‖c d‖ with hR
  have hRs : Summable fun d => if d = (0 : Fin g → ℤ) then (0 : ℝ) else ‖c d‖ :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have w795422 : ∀ t', Summable fun d => if cls d = t' then ‖c d‖ else 0 := fun t' =>
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hs : ∀ t', Summable fun d => if cls d = t' then c d else 0 := fun t' =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have w610352 : ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ = R := by
    refine (tsum_subtype {d : Fin g → ℤ | d ≠ 0} fun d => ‖c d‖).trans ?_
    congr 1
    funext d
    by_cases hd : d = 0 <;> simp [hd]
  have w221876 : 0 ≤ R := tsum_nonneg fun d => by split_ifs <;> simp
  have hA : ‖(∑' d, if cls d = t then c d else 0) - c 0‖ ≤ R := by
    rw [(hs t).tsum_eq_add_tsum_ite 0]
    simp only [h0, ↓reduceIte, add_sub_cancel_left]
    have hn : Summable fun d => ‖if d = 0 then 0 else if cls d = t then c d else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun d => by split_ifs <;> simp) hRs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    exact Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn hRs
  have hB : ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ ≤ R := by
    calc ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖
        ≤ ∑ t' ∈ Finset.univ.erase t, ∑' d, (if cls d = t' then ‖c d‖ else 0) := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hn : Summable fun d => ‖if cls d = t' then c d else 0‖ :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun d => by split_ifs <;> simp) (w795422 t')
          exact (norm_tsum_le_tsum_norm hn).trans
            (Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn (w795422 t'))
      _ = ∑' d, ∑ t' ∈ Finset.univ.erase t, (if cls d = t' then ‖c d‖ else 0) :=
          (Summable.tsum_finsetSum fun t' _ => w795422 t').symm
      _ ≤ R := by
          refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun t' _ => w795422 t') hRs
          rw [Finset.sum_ite_eq]
          by_cases hd : d = 0
          · subst hd
            simp [h0]
          · simp only [hd, ↓reduceIte]
            split_ifs <;> simp
  have hdiag : ‖c 0‖ - R ≤ ‖∑' d, if cls d = t then c d else 0‖ := by
    have := norm_sub_norm_le (c 0) (∑' d, if cls d = t then c d else 0)
    rw [norm_sub_rev] at this
    linarith
  rw [w610352] at hdom
  linarith

private lemma w278100 (w326255 : w741458) (w598609 : w929700)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (u : (Fin g → ZMod (a + b)) → Fin g → ℤ)
    (hsum : ∀ t, Summable fun d =>
      ‖w307526 a b τ (u t) (w878286 (a + b) t - u t) d‖)
    (hdom : ∀ t, 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0},
      ‖w307526 a b τ (u t) (w878286 (a + b) t - u t) d.1‖ <
        ‖w307526 a b τ (u t) (w878286 (a + b) t - u t) 0‖)
    (t : Fin g → ZMod (a + b)) :
    w330729 (a + b) τ (w878286 (a + b) t) ∈ w837763 a b τ := by
  have hn : 0 < a + b := by omega
  have : NeZero (a + b) := ⟨hn.ne'⟩
  set M : Matrix (Fin g → ZMod (a + b)) (Fin g → ZMod (a + b)) ℂ := fun t t' =>
    ∑' d, if w353766 (a + b) (w878286 (a + b) t + (a : ℤ) • d) = t' then
      w307526 a b τ (u t) (w878286 (a + b) t - u t) d else 0 with hM
  have w557112 : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    exact w527148 (fun d => w353766 (a + b) (w878286 (a + b) k + (a : ℤ) • d))
      (fun d => w307526 a b τ (u k) (w878286 (a + b) k - u k) d) k
      (by simp [w735390]) (hsum k) (hdom k)
  have w354342 : ∀ z, (fun t => w330729 a τ (u t) z * w330729 b τ (w878286 (a + b) t - u t) z)
      = M *ᵥ fun t' => w330729 (a + b) τ (w878286 (a + b) t') z := by
    intro z
    funext t
    have hs : u t + (w878286 (a + b) t - u t) = w878286 (a + b) t := by abel
    rw [w598609 g a b τ ha hb hτ (u t) _ z, hs]
    have hper : ∀ d, w330729 (a + b) τ (w878286 (a + b) t + (a : ℤ) • d) z =
        w330729 (a + b) τ (w878286 (a + b)
          (w353766 (a + b) (w878286 (a + b) t + (a : ℤ) • d))) z := fun d => by
      rw [w685188 _ hn]
    simp only [hper]
    exact w896244 (fun d => w353766 (a + b) (w878286 (a + b) t + (a : ℤ) • d))
      (fun d => w307526 a b τ (u t) (w878286 (a + b) t - u t) d) (hsum t)
      (fun t' => w330729 (a + b) τ (w878286 (a + b) t') z)
  have hinv : w330729 (a + b) τ (w878286 (a + b) t) = ∑ t', M⁻¹ t t' •
      (w330729 a τ (u t') * w330729 b τ (w878286 (a + b) t' - u t')) := by
    funext z
    have h1 := congrArg (fun w => (M⁻¹ *ᵥ w) t) (w354342 z)
    simp only [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr w557112), one_mulVec] at h1
    rw [← h1]
    simp [mulVec, dotProduct, Finset.sum_apply]
  rw [hinv]
  refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_, _, w326255 g a τ ha hτ (u t'), w326255 g b τ hb hτ _, rfl⟩

private lemma w429563 (K : ℝ) {a b : ℕ} (ha : ⌈2 * K⌉₊ + 1 ≤ a) (hb : ⌈2 * K⌉₊ + 1 ≤ b) :
    K ≤ (a * b : ℝ) / (a + b) := by
  have hN : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
  have w595136 : (0 : ℝ) ≤ (⌈2 * K⌉₊ : ℝ) := Nat.cast_nonneg _
  have w350021 : (⌈2 * K⌉₊ : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have w457901 : (⌈2 * K⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < a + b := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ b),
    mul_nonneg (by linarith : (0 : ℝ) ≤ b - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ a)]

end Helpers

theorem w510488 : w960567.w177486 := by
  intro K₀ w326255 w951566 w598609 w113497 g c hc
  have hK := w113497 g c hc
  beta_reduce
  generalize K₀ g c = K at hK ⊢
  intro a b ha hb τ hτ w418967 F hF
  have ha0 : 0 < a := by omega
  have w055743 : 0 < b := by omega
  have w143865 : 0 < a + b := by omega
  have hκ : K ≤ (a * b : ℝ) / (a + b) := w429563 K ha hb
  have w005232 : ∀ t : Fin g → ZMod (a + b),
      (Summable fun d => ‖w307526 a b τ (w048654 a b (w878286 (a + b) t))
        (w878286 (a + b) t - w048654 a b (w878286 (a + b) t)) d‖) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖w307526 a b τ
        (w048654 a b (w878286 (a + b) t))
        (w878286 (a + b) t - w048654 a b (w878286 (a + b) t)) d.1‖ <
        ‖w307526 a b τ (w048654 a b (w878286 (a + b) t))
          (w878286 (a + b) t - w048654 a b (w878286 (a + b) t)) 0‖ := by
    intro t
    obtain ⟨h1, h2⟩ := hK τ hτ w418967 _ hκ _
      (w892086 a b ha0 w055743 (w878286 (a + b) t))
    refine ⟨?_, ?_⟩
    · simp only [w586495]
      exact h1
    · rw [w502885]
      simp only [w586495]
      exact h2
  refine Submodule.span_le.mpr ?_ (w951566 g (a + b) τ w143865 hτ F hF)
  rintro _ ⟨s, rfl⟩
  rw [← w685188 (a + b) w143865 τ s]
  exact w278100 w326255 w598609 ha0 w055743 hτ
    (fun t => w048654 a b (w878286 (a + b) t)) (fun t => (w005232 t).1) (fun t => (w005232 t).2)
    (w353766 (a + b) s)

end w439130.w611278
