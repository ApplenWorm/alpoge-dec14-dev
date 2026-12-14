module
public import P.M25115
public import P.M88140
public import P.M21709

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [w523590 k L] in
private theorem w245975 (P : v921748 k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.w866371 _).1 (by rw [P.w621130])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem w601054 (P : v921748 k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.w866371 _).1 (by rw [P.w621130]), P.w362701 (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.w265443 hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.w254328 h.1 hx, h.2]⟩

private theorem w273448 (P : v921748 k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.w406644 hf).2 c))

omit [IsAlgClosed k] [w523590 k L] in
private theorem w027250 {D : w385141 k L} (h : 0 ≤ D) (P : v921748 k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem w611854 (x : L) (hπ : 0 < π.natDegree) :
    (w269440 k (aeval x π))⁻ = (π.natDegree : ℤ) • (w269440 k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, w042603]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.w866371 _).2
      ((w245975 P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.w866371 x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (w245975 P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.v121985 (aeval x π) = π.natDegree * P.v121985 x := by
      rw [← P.w674486, zpow_natCast]
      simp only [v921748.v121985, hlead, map_pow]
    have hneg : P.v121985 x < 0 := not_le.1 fun c => (not_le.2 h) ((P.w866371 x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem w278631 (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (w611854 x hπ)
  rw [w674317 ht, map_zsmul, w674317 hx, smul_eq_mul] at this
  exact_mod_cast this

theorem w626574 {t : L} (ht : Transcendental k t) (P : v921748 k L) (a : k) :
    P.v121985 (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [w148549] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← w978816 hs]
  refine le_trans ?_ (w027250 (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, w042603]
  exact le_max_left _ _

theorem w309741.w164896 (h : w309741 x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (w650994 G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : v921748 k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    w966096 x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.v121985 (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have w000881 : P.ev (aeval x π) = π.eval b := (w601054 P hx π).2
  have w217862 : (w650994 G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (w000881.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    w273448 P (w601054 P hx q).1 (by rw [(w601054 P hx q).2]; exact hq)
  have w926297 := h.w870109 hx (one _ w217862.1)
  refine ⟨w926297, one _ w217862.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have w108786 : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [w108786]; exact w217862.2)
  have hx1 : P.v121985 (x - algebraMap k L b) = 1 :=
    w926297.w318532 h.monic h.aeval_eq_zero h.w477668
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, v921748.v121985] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [w000881, hfac, P.v232594 hx0 hu0, hx1, v921748.v121985, hu1]
  simp

omit [IsAlgClosed k] in
theorem w309741.w772975 {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : w309741 x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : w856334 n G₀) {B : F[X]}
    (hB : B = w038230 (2 * n ^ 2) (w650994 n G₀)) :
    w650994 n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (w850227 (2 * n ^ 2) B).Monic ∧
      (w850227 (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (w650994 n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((w850227 (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((w850227 (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (w128588 (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := w275895 h.transcendental
  have w875819 : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : w903725 k x := w847999 h.transcendental h.w477668
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : w650994 n G₀ ≠ 0 := by
    have h0 := h.w297035 hsep
    rw [w875819, w274582] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have w795580 : (w650994 n G₀).natDegree ≤ 2 * n ^ 2 := w880626 fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨w536209, w259668, hdvd⟩ := w266301 hN w795580
  rw [← hB] at w536209 w259668 hdvd
  obtain ⟨w022361, w513159⟩ := w851053 w536209 w259668
  refine ⟨hN, w536209, w259668, w022361, w513159, fun b hb => ?_⟩
  have w922243 : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, w259668]
  obtain ⟨i, hi⟩ := w953466 (w536209.map _) w922243 b (by
    rcases hb with hb | hb
    · rw [w274582] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [w317973 w536209 w259668]
      exact Or.inr hb)
  exact ⟨i, by rw [← w317973 w536209 w259668, hi, w042791 w536209 w259668]⟩

end w439130.w250134
