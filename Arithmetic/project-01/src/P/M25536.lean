import P.M89658

namespace w439130.w906888.w682013.v992012

variable {A : v166225} {n : ℕ} (L : w140411 A n)

private theorem w578852 (hU : L.v502187) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem w010460 (hU : L.v502187) : 0 ≤ L.J := by
  have hx := w578852 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem w051056 (hU : L.v502187) : 3 * L.x ≤ L.J := by
  have hx := w578852 L hU
  have hH := hU.size.2.2.1
  have w715732 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem w348533 (hU : L.v502187) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold w140411.κ₁
  linarith

private theorem w942303 (hU : L.v502187) : 0 ≤ L.w630835 := by
  have := w010460 L hU
  unfold w140411.w630835
  positivity

private theorem v327209 (hB : w777329) (hU : L.v502187) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := w010460 L hU
    unfold w140411.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem w550964 (P : A.w682678) : w999350 P fun _ _ : Unit => (1 : A.v129527) := by
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem w099981 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem v106699 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem v708517 (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem w217144 (hB : w777329) (hD : w783373) (hU : L.v502187) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ w140411.w926195 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := w578852 L hU
  have hκ := w348533 L hU
  induction p with
  | zero =>
    intro _ z j hz _ w681908
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ w140411.w926195 L.x 0 z := by simp [w140411.w926195]
    have hb := (hB L hU).1 z (by linarith) (w681908 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact v327209 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ w681908
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have w480935 := w051056 L hU
    have w462571 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) w462571
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((w140411.v490912 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have w463900 : Real.log (w140411.v490912 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (w140411.v490912 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (w140411.v490912 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have w823810 : 0 ≤ Real.log (w140411.v490912 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      w681908 z' (by simp only [w140411.w926195, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (w140411.v490912 z)) (fun _ _ : Unit => (1 : A.v129527))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (w140411.v490912 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (w140411.v490912 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          w681908 z' (by simp only [w140411.w926195, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have w424931 := w099981 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (v106699 p j)
    have hUc := le_trans (v708517 (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans w424931 hUc) ih₁ ih₂
    exact v327209 L hB hU le_rfl w424931 hd

private theorem w983647 : w308158 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [w308158]

private theorem w539259 (k : ℕ) (hk : k < n) :
    w308158 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [w308158, Pi.single_apply, Fin.ext_iff]

theorem w007232 : w925772 := by
  intro hB hD A n L hU p z hN hp hz hzJ w681908 j hj
  have hx := w578852 L hU
  have w513829 := w010460 L hU
  have w333658 : 0 ≤ z := le_trans (by positivity) hz
  have w351366 := w942303 L hU
  unfold w140411.w564828
  rcases Nat.eq_zero_or_pos j with rfl | w569242
  · rw [w983647]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527))).1
      fun P => w550964 P
    refine v327209 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.w630835 := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [w539259 k hk]
    have h := w217144 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ w681908
    refine v327209 L hB hU ?_ (v708517 p ⟨k, hk⟩) h
    have w999132 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have w177481 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast w177481
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul w999132 hzJ w333658 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC w513829
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have w415429 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold w140411.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.w630835 =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold w140411.w630835
      ring
    rw [e1, e2]
    linarith

end w439130.w906888.w682013.v992012
