module

public import P.M26028
import P.M90125
import P.M77897
import P.M88122

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

theorem w572166 {J : Type} [Fintype J] (x : J → M.F) : (w768039 x).v463997 = ∑ j, (x j).v463997 := by
  have one : w768039 (fun _ : J => (w560912.const 1 : M.F)) = w560912.const 1 := w560912.ext (funext fun a => by
    change w264436 (fun _ => (w560912.const 1 : M.F).step a) = _
    simp only [w560912.w683294]
    split_ifs
    exacts [w800802, w738055])
  simpa only [one, w560912.w120078, one_mul] using w075336 (fun _ => w560912.const 1) x

theorem w622239 (q : ℕ) : v296260 (M.Sub (Fin q)) = q * M.v296260 :=
  (w322504.w038050 (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem w226825 (z : M.F) (q : ℕ) : (w459726 z q).v463997 = (w459726 (0 : M.F) q).v463997 + q * z.v463997 := by
  simp only [w459726, w572166, w560912.w669734, w560912.w745794, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem w894653 (z : M.F) (q : ℕ) (a : ℝ) : (w459726 z q).step a = w264436 fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem w717263 (z : M.F) (c : ℝ) (q : ℕ) : w459726 (z.v933416 c) q = (w459726 z q).v933416 c :=
  w560912.ext (funext fun a => by simp only [w894653, w560912.w328518, sub_right_comm])

theorem w009024 {L : Type*} [w694147 L] {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (c : ℝ) :
    t • x.v933416 c = (t • x).v933416 (t * c) := w560912.ext (funext fun a => by
  rw [w560912.w328518, w560912.w927538 ht, w560912.w927538 ht, w560912.w328518, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem w350145 (c : w569116 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.w324956 g hg q).v463997 = q * (c.v892529 p).v463997 := by
  rw [w560912.w083603, w560912.w083603, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.w324956 g hg q).step a) = q * (c.step a).v857391 := (c.step a).w476950 hg q
  have h₂ : val ((c.v892529 p).step a) = (c.step a).v857391 := (c.step a).w453610 hp
  simp only [h₁, h₂, w622239, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem w847073 (𝔟 : w657597 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.w324956 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.w324956 g m).1 := by
  rw [← 𝔟.w646632 hg m n, v747052.Sub.v205885]
  convert hy using 1
  funext r
  simp only [w830422, w165934, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : v999155 M k) (hk : 2 ≤ k) (hoff : D.w932892 (w110438 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem w196742 (q : ℕ) : w459726 (0 : M.F) q ⊞₂ ξ⁻¹ • D.v565840.w324956 g hg q = w459726 (ξ⁻¹ • D.v565840.v892529 (w110438 g)) q := by
  refine w560912.w044329 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [w560912.w927538 (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (w380618 (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [w560912.w767154, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (w380618 (fun i : Fin q => (ξ⁻¹ • D.v565840.v892529 (w110438 g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := w854636 D hk hg hoff _ m (w847073 hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (w380618 _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [w560912.w927538 (inv_ne_zero h0)]
    refine (D.v565840.v892529 (w110438 g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [w226825, w560912.w064075, w560912.w064075, w350145 hg _ hoff.1, mul_left_comm]

theorem w945502 (q : ℕ) (y : w560912 (M.Sub (Fin q))) : w530770 (D.v565840.w324956 g hg q) y / ξ ≤
    w530770 (w459726 (ξ⁻¹ • D.v565840.v892529 (w110438 g)) q) y - w530770 (w459726 (0 : M.F) q) y := by
  have := w828581 y (w459726 (0 : M.F) q) (ξ⁻¹ • D.v565840.w324956 g hg q)
  rw [w196742 hg D hk hoff hξ h0, w659468, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [w044525 _ y]
  linarith

include hg in
theorem w177853 (c : w569116 M) : D.v565840.w545985 c / ξ ≤ c.v748064 g (ξ⁻¹ • D.v565840.v892529 (w110438 g)) := by
  refine ge_of_tendsto (c.w596960 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.v565840.w215048 hg c q) ξ.coe_nonneg).trans (w945502 hg D hk hoff hξ h0 q _)

include hg in
theorem w798403 (hM : M.v296260 = 1) (z : M.F) :
    w225675 (D.v565840.v892529 (w110438 g)).w219048 ^ 2 / ξ - dist z.w219048 (ξ⁻¹ • (D.v565840.v892529 (w110438 g)).w219048) * w225675 (D.v565840.v892529 (w110438 g)).w219048
      + z.v463997 * (D.v565840.v892529 (w110438 g)).v463997 ≤ D.v565840.v748064 g z := by
  refine ge_of_tendsto (D.v565840.w596960 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := w945502 hg D hk hoff hξ h0 q ((D.v565840.w324956 g hg q).v933416 (-(D.v565840.v892529 (w110438 g)).v463997))
  have w883187 := w350145 hg D.v565840 hoff.1 q
  have w123713 := D.v565840.w303705 hg q
  rw [D.v565840.w439138 hoff.1] at w123713
  set h := D.v565840.v892529 (w110438 g)
  set H := D.v565840.w324956 g hg q
  have m0 : (H.v933416 (-h.v463997)).v463997 = 0 := by rw [w560912.w669734, w883187, w622239, hM]; ring
  have w715399 : w530770 H (H.v933416 (-h.v463997)) = q * w225675 h.w219048 ^ 2 := by
    rw [w560912.w744319, w206583, w123713, w883187, w560912.w643623 (L := M.Sub Unit) hM]; ring
  have n0 : w225675 (H.v933416 (-h.v463997)) ^ 2 = q * w225675 h.w219048 ^ 2 := by
    rw [← w206583, w560912.w129695, m0, w715399, mul_zero, add_zero]
  have w994276 := w000746 (H.v933416 (-h.v463997)) (w459726 (ξ⁻¹ • h.w219048) q) (w459726 z.w219048 q)
  have bound : w225675 (H.v933416 (-h.v463997)) * dist (w459726 (ξ⁻¹ • h.w219048) q) (w459726 z.w219048 q) =
      q * (dist z.w219048 (ξ⁻¹ • h.w219048) * w225675 h.w219048) := by
    refine (sq_eq_sq₀ (mul_nonneg (w603083 _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (w603083 _)))).1 ?_
    rw [mul_pow, n0, w070130, dist_comm]; ring
  have e₁ : w530770 (H.v933416 (-h.v463997)) (w459726 (ξ⁻¹ • h.w219048) q) = w530770 (w459726 (ξ⁻¹ • h) q) (H.v933416 (-h.v463997)) := by
    rw [w560912.w219048, w009024 (inv_ne_zero h0), w717263, w560912.w744319, m0, mul_zero, add_zero,
      w044525]
  have e₂ : w530770 (H.v933416 (-h.v463997)) (w459726 z.w219048 q) = w530770 (w459726 z q) H - h.v463997 * (w459726 z q).v463997 := by
    rw [w560912.w219048, w717263, w560912.w744319, m0, mul_zero, add_zero, w560912.w129695, w044525]; ring
  rw [bound, e₁, e₂, w226825] at w994276
  rw [w715399, w560912.w744319 (w459726 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end v522024
end w904492
end w357961
