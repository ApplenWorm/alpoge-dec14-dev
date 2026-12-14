module
public import P.M65490
public import P.M24525
public import P.M70646
public import P.M00559

@[expose] public section

noncomputable section

open w439130.V.w618655

namespace w439130.w250134

variable {G : ℕ → ℕ} {i b : ℕ} {s : w119141}

private theorem w650481 (hG : w767388 G) (h : s.w841495 (G^[i] b)) :
    2 ^ (s.σ.w095456 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) ≤ G^[i + 15] b := by
  have hn : s.σ.w095456 * s.β.d ≤ G^[i + 4] b :=
    hG.v904578 (h.model.w292778 hG) (hG.up h.branch.degree (by omega))
  have w367731 : s.β.r + 2 ≤ G^[i + 2] b := hG.v749740 (hG.v749740 h.branch.values)
  have w462571 : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.v049081 w367731 (hG.up h.branch.values (by omega))
  have hF : Fintype.card (w852238 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact w611590 hG h.model.w236986
  have hE : s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263 ≤ G^[i + 13] b :=
    hG.v707039 (hG.up hn (by omega)) (hG.v904578 hF (hG.up (h.w880978 hG) (by omega)))
  exact hG.v904578 (hG.up (hG.w089393 hn) (by omega)) (hG.v049081 (hG.up w462571 (by omega)) hE)

theorem w119141.w841495.w693291 (hG : w767388 G) (h : s.w841495 (G^[i] b)) :
    s.w894684 ≤ (G^[i + 40] b : ℕ) := by
  have hC : w283597 s.w387067 ≤ (G^[i + 30] b : ℕ) := by
    have := w040764 hG (h.w976896 hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.v564028 (i := i + 30) (hG.up (w650481 hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.v564028 (hG.up (hG.v749740 (hG.v749740 h.branch.values)) (by omega))
  have heq : s.w894684 = w283597 s.w387067 * ((2 ^ (s.σ.w095456 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [w119141.w894684]; push_cast; ring
  rw [heq]
  exact hG.w638031 (hG.w181104 (hG.w433981 hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem w140212 (hG : w767388 G) (h : s.w841495 (G^[i] b)) :
    (s.σ.w095456 * s.β.d) ^ 2 * 2 ^ (s.σ.w095456 * s.β.d) * ((s.σ.w095456 * s.β.d * (4 * s.w682452) + 1) *
      (2 * (w406514 s.σ.g 4 + 1)) ^ (s.σ.w095456 * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.w095456 * s.β.d ≤ G^[i + 4] b :=
    hG.v904578 (h.model.w292778 hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.w095456 * s.β.d) ^ 2 * 2 ^ (s.σ.w095456 * s.β.d) ≤ G^[i + 6] b :=
    hG.v904578 (hG.v049081 hn (hG.v764192 (i := i + 2) (by norm_num))) (hG.w089393 hn)
  have hP : 4 * s.w682452 ≤ G^[i + 13] b := hG.v904578 (hG.v764192 (i := i + 10) (by norm_num)) (h.w432669 hG)
  have hB : s.σ.w095456 * s.β.d * (4 * s.w682452) + 1 ≤ G^[i + 15] b :=
    hG.v749740 (hG.v904578 (hG.up hn (by omega)) hP)
  have hS : w406514 s.σ.g 4 ≤ G^[i + 6] b :=
    w953198 hG (i := i + 2) (hG.up h.model.w236986 (by omega)) (hG.v764192 (i := i) (by norm_num))
  have hS2 : 2 * (w406514 s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.v904578 (hG.v764192 (i := i + 5) (by norm_num)) (hG.v749740 hS)
  have w578794 : (2 * (w406514 s.σ.g 4 + 1)) ^ (s.σ.w095456 * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.v049081 hS2 (hG.up (hG.v796781 hn) (by omega))
  exact hG.v904578 (hG.up hA (by omega)) (hG.v904578 (hG.up hB (by omega)) (hG.up w578794 (by omega)))

theorem w119141.w841495.w202898 (hG : w767388 G) (h : s.w841495 (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.w923518 Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.w095456 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.w682452) + 1) *
      (2 * (w406514 s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have w182131 : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.v564028 (hG.up (by rw [hK, hn]; exact w140212 hG h) (by omega))
  have heq : s.w923518 Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [w119141.w923518, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.v904578 (h.model.w292778 hG) (hG.up h.branch.degree (by omega))
    exact hG.v749740 (hG.v796781 this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.w638031 (max_le hc (Nat.cast_nonneg _)) (by omega)
  have w672386 : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.w433981 hc' (hG.v564028 (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.w638031 (hG.w181104 w182131 w672386) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end w439130.w250134
