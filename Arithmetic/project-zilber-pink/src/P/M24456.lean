module
public import P.M63213
public import P.M32868
public import P.M24649
public import P.M57040

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex

variable {g M : ℕ}

private def w056877 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def w760794 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (p : w574215 g) : ℤ :=
  w056877 M c n p.1.1 * w056877 M c n p.1.2

private def w976323 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    w794249 M ^ (8 * ∑ j, w056877 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem w498412 (g : ℕ) : Fintype.card (w574215 g) = w957111 g := by
  rw [w957111, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem w865882 (hM : 0 < M) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    (w056877 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [w056877]
  push_cast
  field_simp

private theorem w670019 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) :
    w249429 (w760794 M c n) := by
  intro p
  simp only [w760794, w897838, abs_mul]
  have h := two_mul_le_add_sq |w056877 M c n p.1.1| |w056877 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem w793316 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    w760794 M c n (w897838 j) = w056877 M c n j * w056877 M c n j :=
  rfl

private theorem w815340 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    w056877 M c n j * w056877 M c n j ≤ w474517 (w760794 M c n) :=
  Finset.single_le_sum (f := fun i => w056877 M c n i * w056877 M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem w955327 (hM : 0 < M) (c : w935068 g M) (B : ℕ) :
    {n : Fin g → ℤ | w474517 (w760794 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : w474517 (w760794 M c n) ≤ B := hn
  have hj : ∀ j, w056877 M c n j * w056877 M c n j ≤ B := fun j =>
    (w815340 M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (w056877 M c n j)
    have h2 := Int.le_self_sq (-w056877 M c n j)
    simp only [w056877] at h h1 h2
    rcases le_or_gt 0 (n j) with w143865 | w143865
    · nlinarith [mul_le_mul_of_nonneg_right hM1 w143865]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 w143865.le]

private theorem w693318 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (n : Fin g → ℤ) (x : w594081 g → ℂ) :
    w976323 s M c n * w410844 M 0 (w760794 M c n) x =
      w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        w745677 (w144437 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := w865882 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (w760794 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w760794, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, w056877 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [w976323, w410844, w745677, w144437, w888679, pow_zero, one_mul,
    Complex.exp_add, w794249, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem w612689 (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (x : w144373 g) :
    HasSum (fun n => w976323 s M c n * w410844 M 0 (w760794 M c n) x.1) ((w616038 s M c).1 x) ∧
      Summable fun n => ‖w976323 s M c n * w410844 M 0 (w760794 M c n) x.1‖ := by
  have hs := w153136 s (τ := w144437 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [w693318 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem w026257 (hM : 0 < M) (e : ℤ) :
    w794249 M ^ e = w794249 M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : w794249 M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [w794249, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : w794249 M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem w632401 {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem w675960 (hM : 0 < M) (c : w935068 g M) (S : Finset (Fin g → ℤ))
    (m : w574215 g → ℤ) : (S.filter fun n => w760794 M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ w056877 M c n j))
    (s := S.filter fun n => w760794 M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : w056877 M c n j * w056877 M c n j = w056877 M c n' j * w056877 M c n' j := by
      rw [← w793316, ← w793316, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := w632401 hsq hs
    simp only [w056877] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem w059620 (hM : 0 < M) (c : w935068 g M) {d K E : ℕ} {F : w034115 g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * w794249 M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((w474517 (w760794 M c n)).toNat + 1) ^ E)
    (hF : ∀ x : w144373 g, HasSum (fun n => a n * w410844 M d (w760794 M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * w410844 M d (w760794 M c n) x.1‖)
    (hd : w912376 d F) : w401280 M d (2 ^ g * K) E F := by
  classical
  have hm := w670019 M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ w474517 (w760794 M c n) ≤ B}.Finite :=
    fun D B => (w955327 hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, w760794 M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [w445112 (d := fun _ => d) hM hm hfin hF]
  set S := (w955327 hM c (w474517 m).toNat).toFinset.filter
    (fun n => w760794 M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ w760794 M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show w474517 (w760794 M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * w794249 M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * w794249 M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, w026257 hM]
  · have hcard := w675960 hM c
      (w955327 hM c (w474517 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((w474517 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((w474517 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((w474517 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem w325630 (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    |w056877 M c n j| ≤ ((w474517 (w760794 M c n)).toNat : ℤ) + 1 := by
  have h1 := w815340 M c n j
  have h2 := Int.self_le_toNat (w474517 (w760794 M c n))
  have h3 : |w056877 M c n j| ≤ w056877 M c n j * w056877 M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (w056877 M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem w720472 (hM : 0 < M) (c : w935068 g M) (j : Fin g) :
    w401280 M 0 (2 ^ g * 1) 1 ((M : ℂ) • w616038 {j} M c) := by
  refine w059620 hM c (fun n => (M : ℂ) * w976323 {j} M c n) (fun n => w056877 M c n j)
    (fun n => 8 * ∑ i, w056877 M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [w976323, w223043, Multiset.map_singleton, Multiset.prod_singleton]
    rw [w865882 hM]
    ring
  · simpa using w325630 c n j
  · obtain ⟨h1, h2⟩ := w612689 hM {j} c x
    have w573381 : ((M : ℂ) • w616038 {j} M c).1 x = M * (w616038 {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [w573381]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * w970752 {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem w221390 (hM : 0 < M) (c : w935068 g M) : w401280 M 1 (2 ^ g) 0 (w252331 M c) := by
  have h := w059620 (d := 1) (K := 1) (E := 0) (F := w252331 M c) hM c (w976323 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, w056877 M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [w976323, w223043]) (fun n => by simp) (fun x => ?_)
    (w246717 M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := w612689 hM 0 c x
    have w573381 : (w252331 M c).1 x = x.1 none * (w616038 0 M c).1 x := rfl
    have ht : ∀ n, w976323 0 M c n * w410844 M 1 (w760794 M c n) x.1 =
        x.1 none * (w976323 0 M c n * w410844 M 0 (w760794 M c n) x.1) := fun n => by
      simp only [w410844, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [w573381]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem w353990 (hM : 0 < M) (E : Fin g → w935068 g M) :
    w401280 M (g + 2) (w511739 g) (w632552 g) (((M : ℂ) ^ g) • w829896 M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (w034115 g) := Matrix.of fun i j => w616038 {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • w829896 M E = w969531 g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have w557112 : w401280 M 0 (g.factorial * (2 ^ w957111 g * (2 ^ g * 1)) ^ g) (g * (1 + w957111 g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := w015244 (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + w957111 g)) (H := fun _ => (2 ^ w957111 g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := w668095 hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => w720472 hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, w498412] at hp
      have hz := hp.v298397 (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have w728137 := ((w552373 (g := g) hM).pow hM (g + 2)).mul hM w557112
  rw [w498412] at w728137
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at w728137
  rw [heq]
  refine w728137.mono ?_ ?_
  · rw [w511739]
    have h1 : 2 ^ w957111 g * (2 ^ w957111 g * 1) ^ (g + 2) * (g.factorial * (2 ^ w957111 g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (w957111 g + w957111 g * (g + 2) + (w957111 g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [w632552]
    nlinarith [Nat.zero_le (g * w957111 g)]

end w439130.w611278.v281166
