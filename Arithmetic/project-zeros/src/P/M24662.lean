module

public import P.M15869
public import P.M48806
public import P.M44989
public import P.M19127
public import P.M13905
public import P.M60539
public import P.M19577
public import P.M87874
public import P.M26866
public import P.M85829
public import P.M35134

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w454377
open w357961 w903466 w080701

variable {A : v746865} {k : ℕ}

theorem w555001 (E : v746865.w494126 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.v968609 (w868010 E s n e) :=
  v746865.w259242 fun v => v746865.w807091 _ (v746865.w739496 fun _ => (E.fin v).2 _)

theorem w425385 (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    w904492.w741098 g e * w904492.w741098 g⁻¹ e = 1 := by
  rw [← w904492.w582074, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), w904492.w593872]

theorem w736054 (E : v746865.w494126 A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : v747052.Sub.pow (Fin e) U ≤ w211527 E v a e := by
  rw [← v747052.Sub.v836588 (w425385 (E.g v) (E.det v) e) U]
  refine v747052.Sub.v146988 _ ?_
  rw [← w904492.w151658.w389757]
  exact w904492.w096462 hU

theorem w225191 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    w837720 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w587268 (hk : 1 ≤ k) (E : v746865.w494126 A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.w858857 ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.w858857 ⟨0, hk⟩ i j).natAbs ≤ v232916 (E.w858857 ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem w732010 (hk : 1 ≤ k) (E : v746865.w494126 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : w827872 E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem w256370 (hk : 1 ≤ k) (E : v746865.w494126 A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : w827872 E s W) (n : ℤ) :
    w322504.w553964 (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1))
        (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * w322504.w553964 (W (n - 3)) := by
  have w424931 : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [v746865.w550236, w322504.w008455, w904492.w918782]
  have h1 := w933796 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), w322504.w553964 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), w322504.w553964 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => w322504.w168669 (w424931 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), w322504.w553964 (W (n - 3)) = (∑ v, s v : ℕ) * w322504.w553964 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem w833258 (d : v622112 A) (hk : 1 ≤ k) (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : w827872 E s W) (n : ℤ) :
    d.deg (w868010 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (w868010 E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have w917250 := w732010 hk E hW
  have w119855 := w587268 hk E
  obtain ⟨w141995, hinj, hN, w723505⟩ := w910033 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with w512847
  have w193155 : ∀ p : (Σ v, Fin (s v)), A.v968609 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have w429428 : A.v968609 (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z) :=
    v746865.w999643 (w555001 E s n _) (v746865.w739496 w193155)
  have w299935 : A.v968609 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← w904492.w151658.w389757]
    exact v746865.w739496 fun _ => hW.word _
  have hle : v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z := by
    rw [v747052.Sub.w016701]
    refine v747052.Sub.w175913 (le_iInf fun v => w736054 E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← w904492.w151658.w389757]
      refine w904492.w096462 fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : w027489 (w837720 ℚ w141995) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := w284324 d w429428 w299935 hle w141995 hinj hN1 hN'
  rw [w723505] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have w583465 : w322504.w553964 (v746865.w373349 w141995 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := w976084 hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine w081155.w323175 (s := ((q : ℚ)⁻¹) • w837720 ℚ s') ?_ _
    rw [Matrix.smul_mul, ← w790957.w073068, hs', w225191, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have w102701 : v746865.w373349 w141995 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      v747052.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine w322504.w481802 (v747052.Sub.w458927 _ _) ?_
    rw [w583465, w322504.w814998, w322504.w814998, hcard, Fintype.card_fin]
  have w237745 : d.deg (v746865.w373349 w141995 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [w102701, ← w904492.w151658.w389757, ← w904492.w151658.w389757,
      d.w296861 fun _ => hW.word _, d.w296861 fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have w472208 : d.deg (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (w868010 E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.w530411 _ _ (w555001 E s n _) (v746865.w739496 w193155), d.w296861 w193155]
  have w660569 : w322504.w553964 (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * w322504.w553964 (W (n - 3)) := w256370 hk E hW n
  have w653423 : w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * w322504.w553964 (W (n + 2)) := by
    rw [w322504.w814998, hcard]
  have w587115 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have w823810 : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast w119855); linarith)
  have hΔ : 0 ≤ w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2)) :=
    sub_nonneg.2 (w322504.w168669 (hW.anti (by omega)))
  have w575453 : 3 * w894435 (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : w894435 (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ w894435 (12 * ∑ v, s v) :=
      w818903 (by omega)
    have h2 : w894435 (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold w894435
      push_cast
      ring_nf
    linarith
  have w728137 : (w322504.w553964 (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z) -
      w322504.w553964 (v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2))) := by
    rw [w587115, w653423]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast w917250
    have hl : w322504.w553964 (v746865.w550236 (w868010 E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * w322504.w553964 (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (w322504.w553964 (W (n - 3)) - w322504.w553964 (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast w917250
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg w823810 hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg w823810 hΔ]
  rw [w237745, w472208] at hrel
  have hP := w728137
  have hM := w575453
  linarith

end w883580.w454377
