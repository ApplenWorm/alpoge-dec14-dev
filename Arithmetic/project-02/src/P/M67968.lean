module
public import P.M77348

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w853243 {x : F} (hx : w903725 k x) : w093574 k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := w917704 hx.1
  unfold w093574
  split_ifs
  exact h.choose_spec


theorem w980338 {x : F} (hx : w903725 k x) (d : Derivation k F F) :
    d = d x • w093574 k x :=
  sub_eq_zero.1 (w123365 hx.2 _ (by simp [w853243 hx]))


theorem w534764 {x t : F} (hx : w903725 k x) (ht : w903725 k t) (f : F) :
    w093574 k x f = w093574 k x t * w093574 k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (w980338 ht (w093574 k x))


omit [IsAlgClosed k] [w523590 k F] in
private theorem w772960 {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem w104147 {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := w275895 ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := w034299 (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := w772960
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have w485496 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    w485496 ▸ adjoin.finiteDimensional (int s)
  have w403806 : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have w073413 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic w403806 (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have w992942 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have w139014 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← w485496, adjoin.finrank (int s), adjoin.finrank (int t), w073413])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM w266924 y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 w266924
      (w139014.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem w646193 {x t : F} (hx : w903725 k x) :
    w903725 k t ↔ w093574 k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := w534764 hx ht x
    rw [w853243 hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := w148549.2 fun ⟨a, e⟩ => h (e ▸ (w093574 k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := w275895 tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine w104147 tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]


theorem w847504 (P : v921748 k F) : w903725 k P.u :=
  ⟨w143784 P P.w622521.2.1, w811652 P P.w622521.2.1⟩


theorem w603002 : ∃ x : F, w903725 k x :=
  w034299

end w655421
