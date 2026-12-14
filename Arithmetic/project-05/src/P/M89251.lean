module
public import P.M89310
public import P.M34158
public import P.M68589

public section

namespace w387988.w206840

open Polynomial

private lemma w049076 {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (w795580 : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have w146431 : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, w795580] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm w146431, mul_one]

theorem w626187 : w748571 := by
  intro G hG r hr f hf w795580 w462571
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := w501191 f hf (by omega)
  rw [w795580] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, w049076 hf w795580 hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := w795580 ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := w462571 i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (w428087 r f g _ y hg h2 hgd w795580 hgf hfg hy hfi)

end w387988.w206840
