import P.M94776

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w336478 w318563 w649541 w182598)
open w439130.w000119.w851393 (v224228)

namespace w592909

theorem w059951 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (w667447 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : w199037 p (w049505 r m) K f ∈ w271546 p (w049505 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine w606670.2 fun b hb => ?_
  rw [w423200.1 (w952297 (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem w105720 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (v129527 K (w049505 r m))}
    {x f : MvPolynomial (w667447 r) K} {n : ℕ} (hx : w199037 p (w049505 r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    w199037 p (w049505 r m) K (x * f) ∈ S * w271546 p (w049505 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (w059951 f hf)

theorem w259937 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem w562369 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    w752526 q s l m κ 1 = 8 * w649541 q s l m κ ∧ 24 * w649541 q s l m κ ≤ w336478 1 q r s l m κ / 2 := by
  refine ⟨by simp [w752526, w318563], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold w336478
  simp only [w318563]
  set T := w182598 q m + w000119.w839360 s l m + w701306 q s l m
  set S := w649541 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end w592909

open w592909 in
theorem w574718 : w592909 := by
  intro w831082 w262360 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := w562369 q s l m κ r hq hr
  set w702044 := w080701.w702044 p
  set w656684 := w701306 q s l m with w745873
  set B := w649541 q s l m κ with hB
  set G := w752526 q s l m κ 1
  set N := w336478 1 q r s l m κ / 2
  set c := v224228 p w702044 m M
  have hc : c ≠ 0 := (hM.map (v224228 p w702044 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := w262360 w702044 r h δ G c h0 hh hc
  set a := (X w667447.w136368 : MvPolynomial (w667447 r) w702044)
  set u := (C c⁻¹ ^ G : MvPolynomial (w667447 r) w702044) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (w656684 + δ) = a ^ w656684 * aeval ![a, X w667447.v198511] h * (u * Q₁) + a ^ G * (u * a ^ w656684 * Q₂) +
      (X w667447.w073645 * a + X w667447.w214677 * X w667447.v198511 - C c) * (u * a ^ w656684 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ w656684) * hE - (a ^ δ * a ^ w656684) * hu1
  have hB1 : w656684 + κ + 1 ≤ B := by rw [w745873, hB, w649541]
  have w578897 : 1 ≤ k := by omega
  have w358853 : w199037 p (w049505 r m) w702044 (X w667447.w073645 * a + X w667447.w214677 * X w667447.v198511 - C c) ∈
      w635708 p w702044 r m k (w673526 p w702044 r (w182598 q m) g₀ θ s₀ n₀ M) := by
    have e : (X w667447.w073645 * a + X w667447.w214677 * X w667447.v198511 - C c : MvPolynomial (w667447 r) w702044) =
        map (v224228 p w702044 m) (w673526 p w702044 r (w182598 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, w673526, w597723]
    rw [e]
    exact w831082 p w702044 r m k _ 4 w578897
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ w656684).totalDegree ≤ w656684 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (w105720 ?_ ?_) (w105720 ?_ ?_)) (w105720 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := w259937 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := w259937 (w259937 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right w358853)
  · have := w259937 (w259937 hu0 haK) h3
    omega

end w439130.w906888.w042895.w851393
