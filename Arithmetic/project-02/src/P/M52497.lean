module

public import P.M99512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w830403
open w903466 v767560 w904492

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {x y z : X} {n : ℝ}
theorem w067919 (hx : w225675 x ^ 2 = n) (hxy : w530770 x y = 0) : n ≤ w530770 x (x ⊞₂ y) := by
  have := w828581 x x y
  rwa [w206583, hx, hxy, add_zero] at this
theorem w495406 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hxy : w530770 x y = 0) :
    w225675 (x ⊞₂ y) ^ 2 = 2 * n := by rw [w909958, hx, hy, hxy]; ring
theorem w250868 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n) (hxy : w530770 x y = 0)
    (hxz : w530770 x z = 0) : w225675 (x ⊞₂ y) = w225675 (x ⊞₂ z) :=
  (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by rw [w495406 hx hy hxy, w495406 hx hz hxz])
theorem w576687 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n) (hxy : w530770 x y = 0)
    (hxz : w530770 x z = 0) : w530770 (x ⊞₂ y) z ≤ n := by
  have h₁ := w828581 (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (w248048 (x ⊞₂ y) (x ⊞₂ z))
  rw [← w250868 hx hy hz hxy hxz, ← pow_two, w495406 hx hy hxy] at h₂
  have h₃ := w067919 hx hxy
  rw [w044525] at h₃
  linarith
theorem w634562 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n) (hxy : w530770 x y = 0)
    (hxz : w530770 x z = 0) (h : n ≤ w530770 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine w966426 (w250868 hx hy hz hxy hxz).le ?_
  have h₃ := w067919 hx hxy
  rw [w044525] at h₃
  rw [w495406 hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K}
theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem w973904 (z : OnePoint (ZMod p) → M.F) : ∃ h : w250134 p M, h.w106031 ∧ w225675 h = w980156 z ∧
    w980156 z ^ 2 = ∑ s, w628217.v748064 (v343061 p s) (z s) h - h.v201174 := by
  classical
  have H := w518792 p (Finset.univ.map (v343061 (K := K) p)) fun v => z (Function.invFun (v343061 p) v)
  refine ⟨_, H.fin, w722065 p _ _ OnePoint.infty, ?_⟩
  rw [w980156, w590955, ← w722065, ← H.eq, w628217.w943908, Finset.sum_map]
  simp only [Function.leftInverse_invFun (v343061 (K := K) p).injective _]

theorem w928691 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (w980156 z ^ 2 - w980156 z * w225675 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, w795580⟩ := w973904 z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        w612760]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := w145365 p ((v343061 (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at w795580
  have node : ∀ s, w530770 h (w628217.w220534 _ (z a ⊞₂ z b)) + c * w628217.v748064 (v343061 p s) (z s) h ≤
      w980156 z * w225675 ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := w628217.w024730 h (w628217.w220534 _ (z a ⊞₂ z b)) (v343061 p s)
    have h₂ := mul_le_mul_of_nonneg_left (w628217.w863831 h (v343061 p s) (z s)) c.coe_nonneg
    have h₃ := w828581 (h.v892529 (v343061 p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (w248048 (h.v892529 (v343061 p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [w628217.w714518] at h₁
    rw [w659468, w044525 _ (z s)] at h₃
    rw [w628217.w528274, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [w795580]
  linarith

theorem w687075 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, w225675 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → w530770 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ w980156 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (w994966 : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ w980156 z := w603083 _
  have sq : ∀ t, w225675 ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * w530770 (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [w909958, w495406 (hn a) (hn b) (h0 a b hab), w889675, mul_pow, hn, w659468, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ w980156 z ^ 2 - w980156 z * w225675 ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := w576687 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : w225675 ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ w980156 z := by
      refine (sq_le_sq₀ (w603083 _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [w994966.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (w928691 z hab hc)
  have h₂ : w980156 z ^ 2 ≤ w225675 ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (w980156 z - w225675 ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine w634562 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s w994966) ?_
  rw [sq s] at h₂
  nlinarith

end w357961.w080701.w830403
