import P.M86950
import P.M85332
set_option autoImplicit false

namespace w858682.Val
open w955610 w456828 w740347 w740347.w307492
attribute [local irreducible] w456828.w731930

theorem w118237 (n g : ℕ) : w236842 (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (w896229 _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 _ _)
    have a1 : Le 4 (T 0 g) (v551004 g) := .add (.mul (.pow x x) x) .v952775
    have a2 : Le 18 (T 0 g) (w570428 (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .v952775
    have a3 : Le 21 (T 0 g) (w074350 (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .v952775
    have a : w582664 (T 8) g ≤ T 28 g := w560616 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .v570375 ((ih _).trans (w938509 a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .v570375 (a.trans (w459084 (by omega) le_rfl))
    exact w560616 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem w288624 {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : w691908 k g y a ↔ w272355 k g y a := .rfl
theorem w530067 (alg : w655437) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : w123946 k L (T 8) := by
  refine ⟨w433651 8, fun τ κ _ _ g y u P i l o a d => w288624.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => w288624.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem v952775 {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨w560616 3 (31 * n) (.mul (.v570375 (l.trans b)) (.pow (.v570375 b) (.v570375 (h.trans (w433651 _ g))))) (by omega), b.trans (w459084 (by omega) le_rfl)⟩
attribute [local irreducible] T w236842
theorem v807956 (alg : w655437) (w761449 : w206699) : w858682.w025473 := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have w571971 : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, w617143, w020316, w209388⟩ := w500014 (w530067 alg k L) (n + 1) y g A c.tb.1 w571971 fun a m => f.2.2 ⟨a, m⟩
  choose U u1 w780697 w991243 using fun z : Z => w761449 k L n D y c _ z.1 (w020316 z.1 z.2)
  obtain ⟨w747348, w583709⟩ := v952775 (w118237 (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le w617143)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans w747348, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(w780697 z u m).1, fun i => ((w780697 z u m).2 i).trans w583709⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, w247127, w187560, w850106⟩ := w209388 O
  obtain ⟨u, m', q⟩ := w991243 ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s w575353 ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := w723203 k L n D y c γ r l s w575353 reg (W.comap φ) (fun c => (congrArg (· ∈ W) (w247127 c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (v888293 W φ p q).1 ((v171196 _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [w187560 a a1, map_one φ, ← map_one e, ← v888293, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, v888293, w187560 _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((v888293 W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, w187560 γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using w850106 j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (w780697 _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end w858682.Val
