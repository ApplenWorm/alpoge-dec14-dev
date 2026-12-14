module

public import P.M66060
public import P.M10566
public import P.M64431
public import P.M26784
public import P.M67572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w827452.w098394

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466 w920300.v493898 w920300.v493898.w827452

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w019026 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (w339513 : q₃ = q₂ * m)
    (w619423 : w524132 ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (w229122 : w323743 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (w573381 : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂) (U : κ × Fin (r + 1) → w131897 → w778835 w.D m)
    (hZU : w369767 (v908891 (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → w131897 → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → w131897 → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → w778835 w.D m) → ZMod ((P : ℕ) ^ n)),
      w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, v780494 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      w883580.w098394 (v918804 S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => w357961.w080701.w136914 (w257088 w q₂ m q₃ v Z U ν)) := by
  classical
  subst w339513
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w773064 : (P : ℕ) ^ n ≤ q₂ := by
    have h := w619423 P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → w778835 w.D q₂) × (κ × Fin (r + 1) → w778835 w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → w778835 w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have w651203 : w369767 (v908891 (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    w063112.w523873 hZU e₁
  obtain ⟨hX, w079495, hI⟩ := w250976.1 w651203
  obtain ⟨E₀, Q₀, w089491, hind, hpr⟩ := w327327 (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX w079495.1 hI (m := (P : ℕ) ^ n) (fun _ => w773064)
  have w594218 : w369767 (v908891 (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine w250976.2 ⟨w089491, w079495, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := w047857.w846005 r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [w593166.w810754]
    exact w593166.w593094 r _
  let G : w131897 → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let w659517 : ((κ × Fin (r + 1) → w778835 w.D q₂) × (κ × Fin (r + 1) → w778835 w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : w369767 G := w063112.w523873 hZU w659517
  let W : κ → w.D → w131897 → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    w114381.v769418 q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, w369767 (W b ι) := by
    intro b ι
    have h1 : w369767 (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      w883580.Field.w865716.w873249.v052606.w051669 hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact w063112.w523873 h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (w114381.w823022 q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      v780494 (fun o => w038725 (q₂ * m) g (W b ι o) ≠ c (w432545 q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => w326876 q₂ m g hgU _ (w593166.w985775 r w573381) (hW b ι)
  choose c w013748 using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → w778835 w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have w122580 : w369767 (v908891 (v908891 (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → w778835 w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → w778835 w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact w063112.w523873 w594218 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, w122580, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have w041411 : w369767 (v908891 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨w950780, w215240, hI'⟩ := w250976.1 w594218
      have h2 : w369767 (v908891 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        w063112.w523873 w950780 (Equiv.arrowProdEquivProdArrow _ _ _)
      exact w250976.2 ⟨(w250976.1 h2).1, w215240, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → w778835 w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (w593166.w982610 r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨w783730, -, w568827⟩ := w250976.1 w041411
    exact (Indep.w381272 w783730 w568827 fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have w167635 : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        w038725 (q₂ * m) g (W b ι o) = c b ι (w432545 q₂ m (W b ι o)) →
        w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          w398963 ((P : ℕ) ^ n) (w357961.w080701.w136914 (w257088 w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz w120650
      have w539582 : w432545 q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact w114381.w668486 q₂ m _
      rw [w539582] at w120650
      have hX : w257088 w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [w593166.w810754]
        rfl
      have hlift := congrFun (w779722 (q₂ * m) g (W b ι o)) i
      have w107972 : w357961.w080701.w136914 (w257088 w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (w864679 (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • w038725 (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [w357961.w080701.w136914, w864679, hX]
      have w133151 : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [w114381.w233953]
        push_cast
        ring
      simp only [w398963, w107972, w120650, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, w864679, w133151]
      have key := w114381.w804186 (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((w047857.w846005 r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← w593166.w810754]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          w398963 ((P : ℕ) ^ n) (w357961.w080701.w136914 (w257088 w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        w038725 (q₂ * m) g (W b ι o) ≠ c b ι (w432545 q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (w167635 o hc.1 hc.2)
    have h1 : (v780494 fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (w114381.w820180 (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := w013748 b ι
    refine le_trans (w114381.w775159 hsub) (le_trans (w114381.w891172 _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (w229122 (b, i, ι)).1
      have w220255 : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have w094685 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have w687945 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have w463900 : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) w220255) hf
      have w040100 : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have w190203 : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ w190203, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := w619423 P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have w846707 : 0 < S⁻¹ := inv_pos.2 hS0
    have w038255 : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have w227885 : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have w694113 : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have w620640 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ w846707.le (by linarith)
      have w739633 : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ w739633
            have w300377 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one w846707.le (by linarith) (by norm_num)
            have w820765 : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one w846707.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have w033666 : w883580.v918804 S = S⁻¹ ^ 20 := rfl
    rw [w033666]
    linarith

end w920300.v493898.w827452.w098394
