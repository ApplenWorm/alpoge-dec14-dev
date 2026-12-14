import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (w932892 w060389)

namespace w983002

theorem w358064 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w463900 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left w463900 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end w983002

theorem w768730 : w553524 := by
  intro lattice w593960 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.v132842 q).w907786 (R.v749107 q m) = 0 := ((A.v132842 q).w453492 _ 0).2.1
  have w731930 := K.S.w727006.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := w731930.box q (R.v749107 q m) y z K.S.w392597 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := w983002.w358064 K.S.w727006.nonneg K.S.one_le
    have w575453 := hK.w894435
    simp only [v501792.w894435] at w575453
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, w994600⟩ := hg
    have w512847 : w060389 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => w080701.Renaming.w238273 w994600 hdisj.symm (R.w279447 x.1 x.2)
    have w028350 : w932892 (w060389 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [w512847]
      have h0 : w932892 (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [w932892, w080701.v780494]
      exact h0.trans hK.w987722.1.le
    have hd := hfix g w028350
    have e1 := (w731930.inv q g (g⁻¹ • R.v749107 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (w731930.w994276 q (g⁻¹ • R.v749107 q m) (R.v749107 q m) ((A.w713460 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.v749107 q m) (R.v749107 q m) = dist (g • R.v749107 q m) (R.v749107 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have w142431 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ w225675 y.w219048 := dist_nonneg
    have w270717 : 0 ≤ K.w485201 60 := (hK.w317451 60).le
    have w078760 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.w189020 (i := 0) (j := 13) (by norm_num)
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
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := w593960 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.w285291 hy.1
    simp only [v166225.w781854]
    linarith

end w439130.w906888.w682013.v992012
