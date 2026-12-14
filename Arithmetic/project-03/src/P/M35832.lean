module
public import P.M86706
public import P.M41602
public import P.M63384

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L] {A : w385141 k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem w788771.w759398 (h : w788771 A s G) (h' : w788771 A s' G')
    (hn : G.natDegree = n) {P : v921748 k L} (hP : P.1 (w125730 s) ≤ 1) :
    P.1 (w984198 s' G' / s 0 ^ n) = 1 ↔ w966096 (w125730 s') (w949413 s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.v416253
    have e' := h'.v416253
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.w709603 P).1 hP
  rw [← h'.w476935, w279540, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem w788771.w928400 (h : w788771 A s G) (h' : w788771 A s' G') (hn : G.natDegree = n)
    (w365556 : ∀ P : v921748 k L, (P.1 (w125730 s) ≤ 1 ∧ P.1 (aeval (w125730 s) (w650994 n G)) = 1) ∨
      w966096 (w125730 s') (w949413 s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (w107972 : w984198 s' G' / s 0 ^ n * aevalAeval (w125730 s) (w949413 s) (derivative G) =
      aevalAeval (w125730 s) (w949413 s) N) {c : k[X]} (hc : c * w650994 n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (w650994 n G) := by
  set x := w125730 s
  set y := w949413 s
  set u := w984198 s' G' / s 0 ^ n
  have hG := h.w284285
  have hsep := h.w346957
  have := hG.v245173
  have hn' : G'.natDegree = n := by
    have e := h.v416253
    have e' := h'.v416253
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.w417036.2 hsep
  have e1 := hG.w842894 (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.w842894 N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) w107972
    rw [map_mul, ← e2, ← hc, map_mul, w650994, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have w937357 : ∀ Q : v921748 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have w926297 := (w365556 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.w476935 Q).2 w926297
    have hs0 : ¬ w279540 A (s 0) Q := fun hh => absurd ((h.w709603 Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (w984198 s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [w279540] at hs1
    simp only [u, x, w125730, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, w795580⟩ := w471957 hsep hnorm w937357
  rw [← hG.natDegree_eq, hn] at w795580
  refine ⟨hc0, w795580, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (w650994 n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine w896287 hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (w650994 n G).IsRoot a)
  have hq' : aeval x (w650994 n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have w094685 : Q.1 (aeval x q) ≤ 1 := by
    simpa using w090161 Q hxQ
      (w001267 Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have w049608 : Q.1 (aeval x (w650994 n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' w094685).trans_lt hQ
  have w926297 := (w365556 Q).resolve_left fun hh => (hh.2 ▸ w049608).ne rfl
  exact (h.w759398 h' hn hxQ).2 w926297

end w439130.w250134
