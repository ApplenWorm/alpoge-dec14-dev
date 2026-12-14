import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w358064 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w463900 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left w463900 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem w768730 : w553524 := by
  intro w763812 lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).w907786 (R.v749107 q m) = 0 := ((A.pl q).w453492 _ 0).2.1
  have t1 := w763812.exact.t1
  have t2 := w763812.exact.t2
  have w823203 := w763812.exact.w823203
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (w823203 A d q (R.v749107 q m) hvol).2 K.S.c₀ y z K.S.w392597 K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := w358064 K.S.hA.nonneg K.S.one_le
    have w575453 := hK.w894435
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, w994600⟩ := hg
    have w512847 : w060389 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => w080701.Renaming.w238273 w994600 hdisj.symm (R.w279447 x)
    have w028350 : w932892 (w060389 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [w512847]
      have h0 : w932892 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [w932892, w080701.v780494]
      exact h0.trans hK.w987722.1.le
    have hd := hfix g w028350
    have e1 := (t1 A d q g (g⁻¹ • R.v749107 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.v749107 q m) (R.v749107 q m) ((A.w713460 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.v749107 q m) (R.v749107 q m) = dist (g • R.v749107 q m) (R.v749107 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have w142431 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ w225675 y.w219048 := dist_nonneg
    have w270717 : 0 ≤ K.w485201 60 := (hK.w317451 60).le
    have w078760 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.w189020 (i := 0) (j := 13) (by norm_num)
      have hL := hK.w085039
      have hLp := hK.w848826
      have w381784 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.w846178.1]
    have w424931 : Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g⁻¹ • R.v749107 q m) (R.v749107 q m)) ≤
        K.w485201 60 * K.J * w225675 y.w219048 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w485201 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) w142431
        _ = K.w485201 60 * w225675 y.w219048 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.w485201 60 * w225675 y.w219048 * K.J := mul_le_mul_of_nonneg_left w078760 (mul_nonneg w270717 hn)
        _ = K.w485201 60 * K.J * w225675 y.w219048 := by ring
    have w387345 : g • y = A.tow058570.v481252 g y := rfl
    rw [w387345, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.v749107 q m) (R.v749107 q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ w225675 y.w219048 := dist_nonneg
    calc -w781854 d q (R.v749107 q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.v749107 q m) v887503.o * w225675 y.w219048 := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * w225675 y.w219048 := mul_le_mul_of_nonneg_right hlip hn

end w439130.E.w816080
