module
public import P.M24456

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex

variable {g M : ℕ}

private def w812299 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def w269392 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (p : w574215 g) : ℤ :=
  w812299 M c n p.1.1 * w812299 M c n p.1.2

private def w526579 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, w812299 M c n j * ((c.2 j : ℕ) : ℤ)

private def w806869 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => w812299 M c n j).prod

private def w907495 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * w794249 M ^ w526579 M c n

private theorem w933624 (hM : 0 < M) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    (w812299 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [w812299]
  push_cast
  field_simp

private theorem w623555 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) :
    w249429 (w269392 M c n) := by
  intro p
  simp only [w269392, w897838, abs_mul]
  have h := two_mul_le_add_sq |w812299 M c n p.1.1| |w812299 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem w778949 (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    |w812299 M c n j| ≤ w474517 (w269392 M c n) := by
  have h1 : w812299 M c n j * w812299 M c n j ≤ w474517 (w269392 M c n) := by
    unfold w474517 w269392 w897838
    exact Finset.single_le_sum (f := fun i => w812299 M c n i * w812299 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |w812299 M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem w765213 (hM : 0 < M) (c : w935068 g M) (B : ℕ) :
    {n : Fin g → ℤ | w474517 (w269392 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : w474517 (w269392 M c n) ≤ B := hn
  have hj : ∀ j, |w812299 M c n j| ≤ B := fun j => (w778949 c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [w812299] at h
    rcases le_or_gt 0 (n j) with w143865 | w143865
    · nlinarith [mul_le_mul_of_nonneg_right hM1 w143865]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 w143865.le]

private theorem w639050 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (n : Fin g → ℤ) (x : w594081 g → ℂ) :
    w907495 s M c n * w410844 M 0 (w269392 M c n) x =
      w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        w745677 (w144437 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := w933624 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (w269392 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w269392, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, w812299 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [w907495, w526579, w410844, w745677, w144437, w888679, pow_zero, one_mul,
    Complex.exp_add, w794249, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem w612689 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M) (x : w144373 g) :
    HasSum (fun n => w907495 s M c n * w410844 M 0 (w269392 M c n) x.1) ((w616038 s M c).1 x) ∧
      Summable fun n => ‖w907495 s M c n * w410844 M 0 (w269392 M c n) x.1‖ := by
  have hs := w153136 s (τ := w144437 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [w639050 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem w568534 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (m : w574215 g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, w269392 M c n = m) ∧
      w852991 M 0 m (w616038 s M c) = ∑ n ∈ S, w907495 s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ w474517 (w269392 M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact w765213 hM c B
  rw [w445112 hM (d := fun _ => 0) (w623555 M c) hfin
    (w612689 hM s c) 0 m]
  refine ⟨(w765213 hM c (w474517 m).toNat).toFinset.filter fun n => w269392 M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (w765213 hM c (w474517 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem w553881 (j : Fin g) (s : Multiset (Fin g)) (c : w935068 g M) (n : Fin g → ℤ) :
    w806869 (j ::ₘ s) M c n = w812299 M c n j * w806869 s M c n := by
  simp [w806869]

private theorem w467921 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = w806869 s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [w223043, w806869]
  | cons j s ih =>
    rw [w897502, Multiset.card_cons, pow_succ, w553881, Int.cast_mul, ← ih, w933624 hM]
    ring

private theorem w462673 (s : Multiset (Fin g)) (c : w935068 g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |w812299 M c n j| ≤ T) : |w806869 s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [w806869]
  | cons j s ih =>
    rw [w553881, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem w847514 (hM : 0 < M) (c : w935068 g M) (m : w574215 g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, w269392 M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ w812299 M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : w812299 M c n j * w812299 M c n j = w812299 M c n' j * w812299 M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (w897838 j)
      simpa [w269392, w897838] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : w812299 M c n j = w812299 M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ w812299 M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ w812299 M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [w812299] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem w484253 (hM : 0 < M) : w794249 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [w794249, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem w026257 (hM : 0 < M) (e : ℤ) :
    w794249 M ^ e = w794249 M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : w794249 M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, w484253 hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem w735847 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M) :
    w401280 M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • w616038 s M c) := by
  classical
  refine ⟨(w395818.mono le_top (w727981 hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * w970752 s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := w568534 hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(w526579 M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (w526579 M c n) hK
      have h2 := Int.emod_nonneg (w526579 M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then w806869 s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [w907495, ← mul_assoc, w467921 hM, w026257 hM]
  · have hT : ∀ n ∈ S, |w806869 s M c n| ≤ (((w474517 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => w462673 s c n fun j => (w778949 c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (w474517 m)])
    have hcard := w847514 hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then w806869 s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then w806869 s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w806869 s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((w474517 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((w474517 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((w474517 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem w498412 (g : ℕ) : Fintype.card (w574215 g) = w957111 g := by
  unfold w957111
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def w796299 : w594081 g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def w700165 (M : ℕ) (f : Frame g M) (s t : w594081 g) : w034115 g :=
  ((M : ℂ) ^ Multiset.card (w796299 t)) • w616038 (w796299 t) M (f s)

private theorem w698644 (hM : 0 < M) (c : w935068 g M) (t : w594081 g) :
    w439130.w056416.w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • w969531 g) *
        ((M : ℂ) ^ Multiset.card (w796299 t)) • w616038 (w796299 t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [w252331, Derivation.leibniz, w257698]
  cases t with
  | none =>
    simp [w671088, w796299]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [w360144, w796299, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem w192496 (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * w957111 g)) • w725268 M f = w969531 g ^ w111681 g * (Matrix.of (w700165 M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := w498412 g
  have hk : w111681 g = w957111 g + (2 * g + 3) := by
    simp only [w111681]
    ring
  have hA : (Matrix.of fun s t : w594081 g =>
      w439130.w056416.w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (f s))) =
      Matrix.of fun s t => (fun t : w594081 g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • w969531 g) t *
        Matrix.of (w700165 M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, w698644 hM]
    rfl
  have w513829 : w439130.w056416.w999892.v882934 (fun s => w252331 M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • w969531 g) ^ w957111 g * (Matrix.of (w700165 M f)).det := by
    rw [w439130.w056416.w999892.v882934, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * w957111 g) * ((2 * Real.pi * I) ^ w957111 g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ w957111 g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (w034115 g) ((M : ℂ) ^ (2 * w957111 g)) *
      algebraMap ℂ (w034115 g) ((2 * Real.pi * I) ^ w957111 g)⁻¹ *
      algebraMap ℂ (w034115 g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ w957111 g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [w725268, w637918, w513829, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (w969531 g ^ (w957111 g + (2 * g + 3)) * (Matrix.of (w700165 M f)).det) * key

theorem w287035 (hM : 0 < M) (f : Frame g M) :
    w401280 M (w111681 g) (w448245 g) (w316664 g) (((M : ℂ) ^ (2 * w957111 g)) • w725268 M f) := by
  classical
  rw [w192496 hM f]
  have hn := w498412 g
  have hE : ∀ s t, w401280 M 0 (2 ^ g) 2 (w700165 M f s t) := fun s t =>
    (w735847 hM (w796299 t) (f s)).mono le_rfl (by cases t <;> simp [w796299])
  have hP : ∀ σ : Equiv.Perm (w594081 g), w401280 M 0 ((2 ^ w957111 g * 2 ^ g) ^ (w957111 g + 1))
      ((w957111 g + 1) * (2 + w957111 g)) (∏ i, Matrix.of (w700165 M f) (σ i) i) := fun σ => by
    have h := w668095 hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (w700165 M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : w401280 M 0 ((w957111 g + 1).factorial * (2 ^ w957111 g * 2 ^ g) ^ (w957111 g + 1))
      ((w957111 g + 1) * (2 + w957111 g)) (Matrix.of (w700165 M f)).det := by
    rw [Matrix.det_apply]
    have h := w015244 Finset.univ (fun _ => (2 ^ w957111 g * 2 ^ g) ^ (w957111 g + 1))
      (fun σ : Equiv.Perm (w594081 g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (w700165 M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).v298397 (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((w552373 (g := g) hM).pow hM (w111681 g)).mul hM hD
  rw [hn, show 1 * w111681 g + 0 = w111681 g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ w957111 g * (2 ^ w957111 g * 1) ^ w111681 g *
        ((w957111 g + 1).factorial * (2 ^ w957111 g * 2 ^ g) ^ (w957111 g + 1)) =
        (w957111 g + 1).factorial * 2 ^ (w957111 g + w957111 g * w111681 g + (w957111 g + g) * (w957111 g + 1)) := by
      ring
    rw [h1, w448245]
    gcongr
    nlinarith [Nat.zero_le (w957111 g * w111681 g), Nat.zero_le (g * w111681 g), Nat.zero_le (w957111 g * g),
      Nat.zero_le (w957111 g * w957111 g)]
  · rw [w316664]
    nlinarith [Nat.zero_le (w957111 g * w111681 g), Nat.zero_le (w957111 g * w957111 g)]

end w439130.w611278.v281166
