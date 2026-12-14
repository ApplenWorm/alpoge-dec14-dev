module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w707049 {a b : ℤ} (h : |a| ≤ |b|) : v023688 a ≤ v023688 b := by
  unfold v023688
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem w868298 {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : v023688 (c : ℤ) ≤ v023688 y := by
  apply w707049
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem w596949 {r v : ℕ} (hr : 1 ≤ r) (w573381 : 1 ≤ v) : 1 ≤ w166787 r v := by
  unfold w166787 w870789
  split_ifs with h
  · simpa using w573381
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem w928024 (r e : ℕ) (a₀ y m : ℤ) : 0 < w351046 r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem w046876 (hM : w966790) (hS : w163691) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (w555067 : w206100 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : w206100 F x y ≠ 0) :
    w348110 (w206100 F 1 0) y (w206100 F x y) * w274711 (w206100 F 1 0) y (w206100 F x y) = y.natAbs ∧
      w274711 (w206100 F 1 0) y (w206100 F x y) ∣ (w206100 F 1 0).natAbs ∧
      w375659 (w206100 F 1 0) y (w206100 F x y) ∣ (w206100 F x y).natAbs ∧
      (w206100 F x y).natAbs / w375659 (w206100 F 1 0) y (w206100 F x y) ∣ (w206100 F 1 0).natAbs ∧
      Nat.Coprime (w375659 (w206100 F 1 0) y (w206100 F x y)) (w348110 (w206100 F 1 0) y (w206100 F x y)) :=
  hS _ _ _ w555067 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem w837134 (hM : w966790) (hS : w163691) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (w555067 : w206100 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : w206100 F x y ≠ 0) (hr : 1 ≤ r) : w351046 r 0 (w206100 F 1 0) y (w206100 F x y) = 1 := by
  have w351207 := (w046876 hM hS hF w555067 hy hxy hm).2.2.1
  unfold w351046
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨w239942, w667311⟩ := Finset.mem_filter.1 hl
  have w159769 := Nat.prime_of_mem_primeFactors w239942
  have w760782 : l ∣ (w206100 F x y).natAbs := (Nat.dvd_of_mem_primeFactors w239942).trans w351207
  have w573381 : 1 ≤ (w206100 F x y).natAbs.factorization l :=
    (w159769.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 w760782
  have := w596949 hr w573381
  omega

theorem w166259 (hM : w966790) (hS : w163691) (hT : w056969) (hE : w019573) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (w555067 : w206100 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : w206100 F x y ≠ 0) (hr : 2 ≤ r) (j : w689035 (r ^ 2 + 1)) :
    eval (w551180 r F x y) (w549034 F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨w728137, -⟩ := w046876 hM hS hF w555067 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (w206100 F 1 0) y (w206100 F x y) hr hm
  have h2 : w551180 r F x y (Sum.inl 2) = w206100 F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (w551180 r F x y) (X (Sum.inl 2) - rename (w173391 (r ^ 2 + 1)) F) = 0
      have hc : w551180 r F x y ∘ w173391 (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (w551180 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (w348110 (w206100 F 1 0) y (w206100 F x y) : ℤ) * (w274711 (w206100 F 1 0) y (w206100 F x y) : ℤ) := by
        rw [← Nat.cast_mul, w728137, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (w351046 r e (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (e : ℕ) ∣ w206100 F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : w551180 r F x y (Sum.inr (e, 0)) = (w351046 r e (w206100 F 1 0) y (w206100 F x y) : ℤ) := by
      simp [w551180]
    have h1 : w551180 r F x y (Sum.inr (e, 1)) =
        w206100 F x y / (w351046 r e (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (e : ℕ) := by
      simp [w551180]
    show eval (w551180 r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem w967076 (hM : w966790) (hS : w163691) (hT : w056969) (hE : w019573) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (w555067 : w206100 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : w206100 F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : v023688 x ≤ B) (w310462 : v023688 y ≤ B)
    (w172686 : v023688 (w206100 F x y) ≤ B) (l : w502142 (r ^ 2 + 1)) : v023688 (w551180 r F x y l) ≤ B := by
  obtain ⟨w728137, -⟩ := w046876 hM hS hF w555067 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (w206100 F 1 0) y (w206100 F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact w310462
    · exact w172686
    · exact (w868298 hy.ne' (Dvd.intro _ w728137)).trans w310462
    · exact (w868298 hy.ne' (Dvd.intro_left _ w728137)).trans w310462
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : w551180 r F x y (Sum.inr (e, 0)) = (w351046 r e (w206100 F 1 0) y (w206100 F x y) : ℤ) := by
        simp [w551180]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, w837134 hM hS hF w555067    hy.ne' hxy hm (by omega)]
        simpa [v023688] using hB0
      · exact (w868298 hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans w172686
    · have h1 : w551180 r F x y (Sum.inr (e, 1)) =
          w206100 F x y / (w351046 r e (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (e : ℕ) := by
        simp [w551180]
      rw [h1]
      exact (w707049 (Int.abs_ediv_le_abs   _ _)).trans w172686

theorem w920521 (hM : w966790) (hS : w163691) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (w555067 : w206100 F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : w206100 F x y ≠ 0) (j : ℕ) (f : w688348 (r ^ 2 + 1)) :
    0 < eval (w551180 r F x y) (w326793 (r ^ 2 + 1) j f) := by
  obtain ⟨w728137, -⟩ := w046876 hM hS hF w555067 hy.ne' hxy hm
  have hu0 : 0 < w348110 (w206100 F 1 0) y (w206100 F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at w728137
    exact (Int.natAbs_pos.2 hy.ne').ne w728137
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [w326793, w551180, hu0]
  · simp [w326793, w551180, w928024]
  · fin_cases i <;> simp [w326793, w551180, hx, hy]
  · simp [w326793]

theorem w275726 (hS : w163691) (hT : w056969) (hE : w019573) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : w206100 F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : w688348 (r ^ 2 + 1) =>
      IsCoprime (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) j f))
        (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) j f')) := by
  obtain ⟨-, w004449, w076856⟩ := hE hT r (w206100 F 1 0) y (w206100 F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [w326793, w551180, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [w326793, w551180, isCoprime_one_left]
    exact (w076856 e').symm
  · fin_cases i' <;> simp [w326793, w551180, isCoprime_one_right]
    exact w076856 e
  · simp [w326793, w551180]
    exact w004449 _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [w326793, w551180] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [w326793, isCoprime_one_right]
  · simp [w326793, isCoprime_one_left]
  · simp [w326793, isCoprime_one_left]

end w439130.v447140
