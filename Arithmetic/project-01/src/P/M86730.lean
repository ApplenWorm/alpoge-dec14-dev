module
public import P.M60411

public section

namespace w439130.w611278.v160468

open MvPolynomial v100749

private lemma w525974 {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : w540970 y {a} = y a := by
  simp [w540970]

theorem w429857 : w933240 := by
  intro R K C _ _ _ _ _ 𝔞 x m hx w573381 G hG w736210
  obtain ⟨N', b, -, hb⟩ := w573381 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J w513829
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 w513829
      obtain ⟨n, hn⟩ := hx.w649057 m G hG w736210 a
      refine ⟨n, ?_⟩
      simp only [w587209, w525974, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [w540970, w587209, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end w439130.w611278.v160468
