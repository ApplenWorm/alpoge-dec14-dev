module
public import P.M41523
public import P.M03688

@[expose] public section

noncomputable section

open w563048.V IntermediateField Polynomial
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

private theorem w493544 {x : F} (hx : w903725 k x) (h : F) :
    {P : v921748 k F | v711957 k x P h ≠ 0} ⊆
      Function.support (w269440 k h) ∪ Function.support (w963748 k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply w694222 hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← v921748.w866371, ← w042603, hnot.1]
  · rw [← v921748.w866371]
    have e := w038727 hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem w410585 {x : F} (hx : w903725 k x) (h : F) :
    {P : v921748 k F | v711957 k x P h ≠ 0}.Finite :=
  (Set.Finite.union (w269440 k h).hasFiniteSupport (w963748 k x).hasFiniteSupport).subset
    (w493544 hx h)

private theorem w935625 {x : F} (hx : w903725 k x) (g h : F) :
    ∑ᶠ P : v921748 k F, v711957 k x P (g + h) =
      ∑ᶠ P : v921748 k F, v711957 k x P g + ∑ᶠ P : v921748 k F, v711957 k x P h := by
  simp_rw [w484795 hx]
  exact finsum_add_distrib (w410585 hx g) (w410585 hx h)

private theorem w524429 {x : F} (hx : w903725 k x) (a : k) (h : F) :
    ∑ᶠ P : v921748 k F, v711957 k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : v921748 k F, v711957 k x P h := by
  simp_rw [w544606 hx]
  exact (mul_finsum _ _).symm

private theorem w845447 {t : F} (ht : w903725 k t) (n : ℤ) :
    ∑ᶠ P : v921748 k F, v711957 k t P (t ^ n) = 0 := by
  have w846707 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : v921748 k F, v711957 k t P (t ^ (-1 : ℤ)) = ((w269440 k t P : ℤ) : k) := by
      intro P
      rw [w042603, ← w428978 ht P w846707, w853243 ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (w269440 k t).support), ← Int.cast_sum]
    · have := w559978 (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.v121985 t) 0 with hlt | w112245
  · rw [w041948 ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.v121985 t
  · apply w694222 ht
    rw [map_mul]
    refine mul_le_one' ?_ (w182509 P ((v921748.w866371 P t).1 w112245))
    rw [← v921748.w866371, v921748.w674486]
    exact hreg
  have hpos : 0 < P.v121985 t := by
    rcases w112245.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') w112245)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, w972126 ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem w846739 {x : F} (hx : w903725 k x) (c : k) (n : ℤ) :
    ∑ᶠ P : v921748 k F, v711957 k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with w467053
  have hdt : w093574 k x t = 1 := by
    rw [w467053, map_sub, w853243 hx, Derivation.map_algebraMap, sub_zero]
  have ht : w903725 k t := (w646193 hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : w093574 k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [w467053, sub_add_cancel]
    rw [this, map_add, w853243 ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : v921748 k F, v711957 k x P (t ^ n) = v711957 k t P (t ^ n) := fun P => by
    rw [w373720 ht hx P, hdx, mul_one]
  simp_rw [e]
  exact w845447 ht n

omit [IsAlgClosed k] [w523590 k F] in
private theorem w896081 {x : F} (hx : w903725 k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem w704375 {x : F} (hx : w903725 k x) (B : k[X]) :
    ∑ᶠ P : v921748 k F, v711957 k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, w935625 hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, w524429 hx, w846739 hx, mul_zero]

private theorem w365052 {x : F} (hx : w903725 k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : v921748 k F, v711957 k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact w704375 hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have w713276 := w896081 hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, w935625 hx, ih, w524429 hx, w846739 hx,
      mul_zero, add_zero]

private theorem w879804 {x : F} (hx : w903725 k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : v921748 k F, v711957 k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      w524429 hx, w704375 hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases w190203 : q.natDegree = 0
    · exact ih q (by omega) p
    have w363424 : q ≠ 0 := by
      rintro rfl
      exact w190203 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => w190203 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, w255358, w392499⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q w363424 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos w363424).2 hc
    have w221876 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at w255358
      exact w363424 w255358
    have w914978 : R.natDegree ≤ n := by
      have w795580 := congrArg natDegree w255358
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) w221876, natDegree_pow,
        natDegree_X_sub_C] at w795580
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 w392499).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have w713276 := pow_ne_zero (rootMultiplicity c q) (w896081 hx c)
    have w941112 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, w221876, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [w255358]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ w941112 w713276, div_eq_div_iff (mul_ne_zero w713276 w941112) (mul_ne_zero w941112 w713276)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, w935625 hx, ih R w914978, w365052 hx, add_zero]

private theorem w888554 {x : F} (hx : w903725 k x) (g : k⟮x⟯) :
    let _ : w523590 k k⟮x⟯ := w610369 (k := k) hx
    ∑ᶠ b : v921748 k k⟮x⟯, v711957 k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : w523590 k k⟮x⟯ := w610369 (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact w879804 (w012463 hx) _ s le_rfl r

private theorem w004975 {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem w315687 {x : F} (hx : w903725 k x) (h : F) :
    ∑ᶠ P : v921748 k F, v711957 k x P h = 0 := by
  let _ : w523590 k k⟮x⟯ := w610369 (k := k) hx
  rw [w004975 _ (w334683 x).v163401 (w410585 hx h)]
  refine (finsum_congr fun b => w660123 hx h b).trans ?_
  exact w888554 hx _

end w655421
