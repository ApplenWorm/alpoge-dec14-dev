import P.M96740

noncomputable section

open Filter Topology

namespace w439130.w705092.w823593
open w439130.w705092.Order w439130.w705092.v256363

variable {k d : ℕ}

private lemma w981887 {R : v352400 d} {u : w767388 k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : w291932 R u L a col) (h' : w291932 R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, w291932 R u L a c → w291932 R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma w892151 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : w014962)
    (v : V) : v556251 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show v394181 (∅ : Finset (Fin (d + 2))) = 1 by simp [v394181, v333374], one_pow]
  exact (hw d V ε v).2.2.1

private lemma w032478 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : w014962) (hε : w141930 ε) {v : V} (w573381 : v556251 ε .univ v) (x : V) : v556251 ε .univ x := by
  obtain ⟨n, hn, h1⟩ := w573381
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := v394181 (Finset.univ : Finset (Fin (d + 2)))
  have w519863 : v380217 ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, w519863, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma w097615 {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < w639045 ε S := by
  have : Finite (Quot fun v w => v380217 ε v (v394181 S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => v380217 ε v (v394181 S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma w794508 (w246779 : w958735) (Q : w032377 k (d + 2)) (w : w767388 k (d + 2)) (v : Fin k) :
    ¬v556251 (Q.ε w) .univ v := by
  intro w573381
  have w408326 := (Q.edges w).1
  have w264725 := w032478 w246779.w649264 w408326 w573381
  have hf := (w246779.w560707 d (Fin k) (Q.ε w) .univ w408326.1).2 w264725
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := w097615 (Q.ε w) .univ
  have hk := Q.w236986
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem w080848 : w929311 := by
  intro w246779 w787261 separated k d Q u L a β v hu w469651 hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : w767388 k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    w291932 Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, v556251 (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + w639045 (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ v121055 {i | col i = t}, ∃ n : ℕ, v380217 (Q.ε w) x g = v380217 (Q.ε w) x (v394181 {i | col i = t} ^ n)
  by_contra w373821
  rw [Filter.not_eventually] at w373821
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine w373821.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases w246779.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (w794508 w246779 Q w v) with
      ⟨n, t, h⟩ | ⟨i, w005232, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, w005232, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have w264725 : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 w264725)).exists
    exact hs t ht hB
  obtain ⟨t, w262778, w450980⟩ := h2
  obtain ⟨hnorm, O, hO, w513036⟩ := w787261 k d Q (u 0) L a β w469651
  obtain ⟨s, ⟨w, col, hw, hcol, w005232, hcard, -⟩, w290170⟩ := (w450980.and_eventually (hu hO)).exists
  obtain ⟨col', w446455, w828552⟩ := w513036 w (by rw [hw]; exact w290170)
  obtain rfl := w981887 w469651.1 hcol w446455
  refine hcusp ⟨β t, w639045 (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (w828552 t w262778).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu w469651 w262778 hb
      (w450980.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have w654578 : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((w828552 t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact w005232 j w654578 x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact w892151 w246779.w649264 x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (w828552 t w262778).1]
    omega

end w439130.w705092.w823593
