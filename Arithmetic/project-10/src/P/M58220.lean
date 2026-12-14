module
public import P.M58719

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real
open scoped MatrixGroups ModularForm

private lemma w543824 {a b d : ℝ} (w437290 : a * d ≠ 0) :
    ((w225595 a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; 0, d] := by
  simp only [w225595, w437290, ↓reduceDIte]
  rfl

private lemma w691014 {a b d : ℝ} (w437290 : a * d ≠ 0) :
    (w225595 a b d).det.val = a * d := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, w543824 w437290, Matrix.det_fin_two_of]
  ring

private lemma w857582 {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    ((w225595 a b d • τ : ℍ) : ℂ) = (a * τ + b) / d := by
  have w437290 : a * d ≠ 0 := (mul_pos ha hd).ne'
  rw [coe_smul_of_det_pos (by rw [w691014 w437290]; positivity)]
  simp [num, denom, w543824 w437290]

private lemma w379769 (G : ℍ → ℂ) {a b d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (τ : ℍ) :
    (G ∣[(2 : ℤ)] w225595 a b d) τ = (a / d : ℂ) * G (w225595 a b d • τ) := by
  have w437290 : a * d ≠ 0 := (mul_pos ha hd).ne'
  have w557112 : 0 < (w225595 a b d).det.val := by
    rw [w691014 w437290]; positivity
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ModularForm.slash_apply, σ, ite_eq_left w557112, ContinuousAlgEquiv.refl_apply,
    w691014 w437290, abs_of_pos (mul_pos ha hd)]
  simp only [denom, w543824 w437290]
  simp
  field_simp

private lemma w331930 (h l n : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) :
    ∑ j ∈ Finset.range l, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) =
      if l ∣ n then (l : ℂ) else 0 := by
  have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  set ζ := cexp (2 * π * Complex.I * (n * h) / l) with hζ
  have w220495 : ∀ j : ℕ, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [w220495]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      exact ⟨m * h, by push_cast; field_simp⟩
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hc : ((n * h : ℕ) : ℂ) = ((m * l : ℤ) : ℂ) := by
        push_cast
        have := congrArg (· * ((l : ℂ) / (2 * π * Complex.I))) hm
        field_simp at this
        linear_combination this
      have hz : ((n * h : ℕ) : ℤ) = m * l := by exact_mod_cast hc
      have hdvd : l ∣ n * h := Int.natCast_dvd_natCast.mp ⟨m, by rw [hz]; ring⟩
      rcases (Nat.Prime.dvd_mul hl).mp hdvd with h' | h'
      · exact hn h'
      · exact hlh h'
    have w021973 : ζ ^ l = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨n * h, by push_cast; field_simp⟩
    rw [geom_sum_eq hζ1, w021973, sub_self, zero_div]

private lemma w520268 (h l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ) (hl : l.Prime)
    (hlh : ¬ l ∣ h)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n) (G τ))
    (τ : ℍ) :
    HasSum (fun n : ℕ ↦ c (l * n) * Function.Periodic.qParam 1 τ ^ n)
      ((∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] w225595 1 ((h * j : ℕ) : ℝ) l) τ) := by
  have w377836 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  set A : ℕ → ℂ := fun n ↦
    if l ∣ n then c n * cexp (2 * π * Complex.I * n * τ / l) else 0 with hA
  have hsum : HasSum A
      ((∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] w225595 1 ((h * j : ℕ) : ℝ) l) τ) := by
    rw [Finset.sum_apply]
    have hj : ∀ j ∈ Finset.range l, HasSum
        (fun n : ℕ ↦ (1 / l : ℂ) * (c n * Function.Periodic.qParam 1
          ((w225595 1 ((h * j : ℕ) : ℝ) l • τ : ℍ) : ℂ) ^ n))
        ((G ∣[(2 : ℤ)] w225595 1 ((h * j : ℕ) : ℝ) l) τ) := by
      intro j _
      rw [w379769 G one_pos w377836]
      simpa using (hG _).mul_left (1 / l : ℂ)
    convert hasSum_sum hj using 1
    funext n
    have hq : ∀ j : ℕ, Function.Periodic.qParam 1
        ((w225595 1 ((h * j : ℕ) : ℝ) l • τ : ℍ) : ℂ) ^ n =
        cexp (2 * π * Complex.I * n * τ / l) *
          cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) := by
      intro j
      rw [w857582 one_pos w377836, Function.Periodic.qParam,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    calc A n = (1 / l : ℂ) * (c n * cexp (2 * π * Complex.I * n * τ / l)) *
          ∑ j ∈ Finset.range l, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) := by
          rw [w331930 h l n hl hlh]
          simp only [hA]
          split_ifs
          · field_simp
          · simp
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hq]
          ring
  have hinj : Function.Injective (fun m : ℕ ↦ l * m) := fun _ _ hab ↦
    Nat.eq_of_mul_eq_mul_left hl.pos hab
  rw [← hinj.hasSum_iff] at hsum
  · convert hsum using 1
    funext m
    simp only [Function.comp_apply, hA, dvd_mul_right, ↓reduceIte]
    congr 1
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · intro x hx
    have hx' : ¬ l ∣ x := by
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    simp [hA, hx']

private lemma w231365 (l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ) (hl : l.Prime)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n) (G τ))
    (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if l ∣ n then (l : ℂ) * c (n / l) else 0) *
        Function.Periodic.qParam 1 τ ^ n)
      ((G ∣[(2 : ℤ)] (((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) * w225595 l 0 1)) τ) := by
  have w377836 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have h1 : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 := by simp
  rw [h1, one_mul, w379769 G w377836 one_pos]
  have hinj : Function.Injective (fun m : ℕ ↦ l * m) := fun _ _ hab ↦
    Nat.eq_of_mul_eq_mul_left hl.pos hab
  rw [← hinj.hasSum_iff]
  · convert (hG (w225595 l 0 1 • τ)).mul_left (l : ℂ) using 1
    · funext m
      have hq : Function.Periodic.qParam 1 ((w225595 l 0 1 • τ : ℍ) : ℂ) ^ m =
          Function.Periodic.qParam 1 τ ^ (l * m) := by
        rw [w857582 w377836 one_pos, Function.Periodic.qParam,
          Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ hl.pos, hq]
      ring
    · simp
  · intro x hx
    have hx' : ¬ l ∣ x := by
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    simp [hx']

private lemma w971099 (e : ℕ → ℂ)
    (he : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ e n * Function.Periodic.qParam 1 τ ^ n) 0) :
    e 0 = 0 := by
  have ht := tendsto_atImInfty_of_hasSum_qExpansion (h := 1) (f := fun _ : ℍ ↦ (0 : ℂ))
    one_pos (by simpa only [smul_eq_mul] using he)
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

private lemma w824411 (k : ℕ) : ∀ e : ℕ → ℂ,
    (∀ τ : ℍ, HasSum (fun n : ℕ ↦ e n * Function.Periodic.qParam 1 τ ^ n) 0) → e k = 0 := by
  induction k with
  | zero => exact fun e he ↦ w971099 e he
  | succ k ih =>
    intro e he
    apply ih (fun n ↦ e (n + 1))
    intro τ
    have h0 := w971099 e he
    have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    have h1 := ((hasSum_nat_add_iff' 1).mpr (he τ)).mul_left
      (Function.Periodic.qParam 1 (τ : ℂ))⁻¹
    convert h1 using 1
    · funext n
      rw [pow_succ]
      field_simp
    · simp [h0]

theorem w779437 : w029130 := by
  refine ⟨fun M h l G c hl hlh hG τ ↦ ?_, fun G c d hc hd ↦ ?_⟩
  · have h1 := w520268 h l G c hl hlh hG τ
    unfold w529830
    by_cases hM : l ∣ M
    · simpa [hM] using h1
    · have h2 := w231365 l G c hl hG τ
      simp only [hM, ↓reduceIte, Pi.add_apply]
      convert h1.add h2 using 1
      funext n
      simp only [not_false_eq_true, and_true]
      ring
  · funext k
    exact sub_eq_zero.mp (w824411 k (fun n ↦ c n - d n)
      (fun τ ↦ by simpa [sub_mul] using (hc τ).sub (hd τ)))

end w387988
