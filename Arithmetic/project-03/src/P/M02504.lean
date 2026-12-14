module
public import P.M25128
public import P.M36884

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w901703 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : w000119 d F) (hd : 3 ≤ d) :
    v999155 1 1 d F where
  pos := one_pos
  le := le_rfl
  w073250 := Nat.coprime_one_left 1
  w641148 := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  w495215 := hF.2
  w844389 := Or.inl ⟨rfl, rfl⟩

theorem w081281 : w755173 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [w755173]

theorem w192954 (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : w851393.w101355 p) (hQ : w851393.w239030 p a b E Q) :
    w851393.v602423 p a b Q ∈ w548977 p w184290 (w080701.w702044 p) (w755173 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (w851393.v602423 p a b Q).IsWeightedHomogeneous (fun v : v973332 w184290 => w755173 a b v.1.1 * w269440 p v)
      ((E : ℝ) / p) := by
    rw [w851393.v602423, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine w851393.w482896 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (w851393.w107957 a b _ (hQ j).1).mul ((w851393.w625972 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact w423200.2 fun m hm => hh (mem_support_iff.1 hm)

theorem w649183 (p : ℕ) [Fact p.Prime] :
    w199037 p (w635352 2) (w080701.w702044 p) (X 1) = X (w851393.w321856 1 0) ^ p := by
  rw [w199037, aeval_X]
  simp only [w317477, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show w635352 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem w053229 (p : ℕ) [Fact p.Prime] (K : ℕ) :
    w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ K ∈ w548977 p (w635352 2) (w080701.w702044 p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (w080701.w702044 p)
    (fun v : v973332 (w635352 2) => (1 : Fin 2 → ℝ) v.1.1 * w269440 p v) (w851393.w321856 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (w851393.w321856 1 0).1.1 * w269440 p (w851393.w321856 1 0))) = (K : ℝ) := by
    have hd : w269440 p (w851393.w321856 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [w649183]
  exact w423200.2 fun m hm => h (mem_support_iff.1 hm)

theorem w680336 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (v129527 K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ w295227 p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : v973332 (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : v973332 (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : v973332 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * w269440 p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : v973332 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * w269440 p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * w269440 p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * w269440 p v₁) =
        (ν : ℝ) := by
      have h0 : w269440 p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : w269440 p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact w910113.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, w695311, w695311]

theorem w823300 (h2 : w851393.w329879) (hS : w851393.w716917) (hD : w851393.w372629) (hE : w851393.w878540) (h3 : w851393.w290315)
    (w512847 : w851393.w362078) : w593378 := by
  intro p _ d ν F x y hF hd hν hp w926297 hxy
  have hΦ : v999155 1 1 d F := w901703 hF hd
  have w729210 : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ w926297 w729210
  obtain ⟨Q, E, T, hT, w789912, hiso, w148147, hind, w713276⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ w926297 hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ w926297 hν hp hT w789912 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ w926297 w729210 hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, w851393.v602423 p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have w745764 : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at w148147
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at w148147
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [w081281] at h
  · have hq := w192954 p 1 1 E Q hiso
    rw [w081281] at hq
    exact w256183 (w053229 p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ K' * w851393.v602423 p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (w419294 p 2 F).coeff 0 ^ (p * (ν - j)) * (w419294 p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact w680336 p (w419294 p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have w640775 : w199037 p (w635352 2) (w080701.w702044 p) (X 1) = w851393.v602423 p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [w649183, w851393.v602423, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (w851393.w321856 1 0) ^ p = w851393.lo p (X 1 ^ p)
      rw [map_pow, w851393.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [w640775, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) w713276
    show w851393.w271110 p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [w512847]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p y).1 h)

end w439130.v447140
