module
public import P.M87424

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w046864 (Z : w507421 B ι R) : R.v296260 = M.v296260 := by
  have h := Z.w884336 (⊤ : M.Sub Unit)
  rw [Z.w771813] at h
  exact h

theorem w378993 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := w322504.w367611 hlt
  rw [Z.w884336, w322504.w038050, w322504.w038050, w046864 Z] at h
  exact lt_irrefl _ h

theorem w609684 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := w322504.w367611 hlt
  rw [Z.w884336, w322504.w629957, w322504.w629957] at h
  exact lt_irrefl _ h

theorem w450033 (𝔟 : w657597 M) (x : OnePoint (w637941 P)) (q : ℕ) :
    (Z.w331390 𝔟 x (q + 1)).map (trunc (w637941 P) q (q + 1)) = Z.w331390 𝔟 x q := by
  have w654578 : ∀ e, trunc (w637941 P) q (q + 1) * trunc (w637941 P) (q + 1) e = trunc (w637941 P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold w331390
  rw [w322504.v818941]
  refine iSup_congr fun e => ?_
  rw [v747052.Sub.v708928]
  unfold w194193
  rw [← Matrix.mul_assoc, w654578]

theorem w866371 {𝔟 : w657597 M} (h : 𝔟.w015542) (x : OnePoint (w637941 P)) (q : ℕ) : 0 ≤ Z.v121985 𝔟 x q := by
  have hg : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have h1 := w322504.w367611.monotone (Z.w910015 h x q)
  rw [(Z.w692982 𝔟).w476950 hg q, (Z.w516638 h).2.1] at h1
  unfold v121985
  linarith

theorem v289214 {𝔟 : w657597 M} (h : 𝔟.w015542) (x : OnePoint (w637941 P)) : Monotone fun q => Z.v121985 𝔟 x q := by
  have hg : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := w322504.w361357 (trunc (w637941 P) q (q + 1)) (Z.w331390 𝔟 x (q + 1))
  rw [Z.w450033] at hsplit
  have w513829 := w322504.w361357 (trunc (w637941 P) q (q + 1)) ((Z.w692982 𝔟).w324956 (w004295 x) (q + 1))
  rw [(Z.w692982 𝔟).w147143 hg (Nat.le_succ q), (Z.w692982 𝔟).w476950 hg, (Z.w692982 𝔟).w476950 hg,
    (Z.w516638 h).2.1] at w513829
  have hk := w322504.w367611.monotone
    (inf_le_inf_right (v747052.Sub.v663963 (trunc (w637941 P) q (q + 1)) ⊥) (Z.w910015 h x (q + 1)))
  push_cast at w513829
  show Z.v121985 𝔟 x q ≤ Z.v121985 𝔟 x (q + 1)
  unfold v121985
  push_cast
  linarith

theorem w816792 (x : OnePoint (w637941 P)) (q : ℕ) : Z.v121985 (w657597.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (w879700 (by rw [w554659]; exact one_ne_zero : (w004295 x).det ≠ 0) q)
  have hF : Z.w682873 (w657597.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [w682873, w657597.w951173, w378993]
  have w082701 : trunc (w637941 P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have w513829 : Z.w331390 (w657597.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold w194193
    rw [← v747052.Sub.v708928, v747052.Sub.w922803 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      v747052.Sub.v726718, w082701, v747052.Sub.v117787]
  unfold v121985
  rw [w513829, w322504.w038050, w657597.w729159, w322504.w038050, w046864 Z]
  simp

theorem w265139 (x : OnePoint (w637941 P)) (q : ℕ) : Z.v121985 (w657597.const (⊥ : M.Sub Unit)) x q = 0 := by
  have w513829 : Z.w331390 (w657597.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [w682873, w657597.w068711, w609684, v747052.Sub.v985778]
  unfold v121985
  rw [w513829, w657597.w729159]
  simp [w322504.w629957]

end w507421

end w883580.Field
