import P.M28213

namespace w439130.w705092.w494574.w561867
open Set Filter w439130.w705092.Order v256363 w823593
open w459383 (w514462)

private theorem w399357 {a : ℕ → ℝ} {β : ℕ → ℂ} {L t t' : ℕ} (ha : StrictMono a)
    (hβ : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) (ht : t < L) (ht' : t' < L) (h : β t = β t') : t = t' := by
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with hlt | hlt
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t + 1) ≤ a t' := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have h1 := hβ t ht
    have h2 := hβ t' ht'
    rw [h] at h1
    have : a (t' + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

private theorem w076606 (hw : w014962) {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (m + 2) → Sym2 V) (v : V) : v556251 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  have hc : v394181 (∅ : Finset (Fin (m + 2))) = 1 := by simp [v394181, v333374]
  rw [hc, one_pow]
  exact (hw m V ε v).2.2.1

theorem w736931 : w427426 := by
  intro w265778 w778486 w512771 w485416 w348553 k d n Q u₀ L a β w469651
  obtain ⟨O₁, w465270, h₁⟩ := w512771 k d n Q u₀ L a β w469651
  obtain ⟨O₂, w502098, h₂⟩ := w485416 k d n Q u₀ L a β w469651
  obtain ⟨w694612, w780645, h₃⟩ := w348553 k d n Q u₀ L a β w469651
  refine ⟨O₁ ∩ O₂ ∩ w694612, inter_mem (inter_mem w465270 w502098) w780645, ?_⟩
  rintro u ⟨⟨hu₁, hu₂⟩, hu₃⟩ col hcol
  obtain ⟨-, hβ, hnorm⟩ := (h₁ u hu₁).2 col hcol
  have w061005 := h₂ u hu₂
  have w824644 := h₃ u hu₃
  have hm : Function.Injective (Q.m u) := by
    intro i i' h
    apply u.2.2.2
    show (u.1.2 i).1 = (u.1.2 i').1
    rw [← (Q.point u i).1, ← (Q.point u i').1, h]
  have w015246 : ∀ p, p ∉ range (Q.j u) → ∃ i, Q.m u i = p := fun p hp => (Q.cover u p).1 hp
  constructor
  · rintro ⟨hN, hinj⟩ p v
    refine w778486.w723875 d (d + n) (Fin k) (Q.j u) (Q.ε u.w482450) (Q.ε' u) (Q.extend u) (v108763 col p) ?_ ?_ v
    · intro w
      have hw := (hnorm (col p) (hcol.2 p).1).1 (hN _) w
      convert hw using 2
      simp [v108763]
    · intro p' hp' q' hq' hpj w226671 w hw g hg w519863
      obtain ⟨i, rfl⟩ := w015246 p' hpj
      obtain ⟨i', rfl⟩ := w015246 q' w226671
      simp only [v108763, Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq'
      exact congrArg (Q.m u) (hinj (w061005 col (col p) i i' hcol hp' hq' w hw g hg w519863))
  · intro hgen w264725
    have hN : u₀.1.v645707 := by
      intro T
      by_cases hT : ∃ t < L, T = β t
      · obtain ⟨t, ht, rfl⟩ := hT
        refine (hnorm t ht).2 fun w => ?_
        by_cases w713276 : ∃ i, col (Q.j u i) = t
        · obtain ⟨i, hi⟩ := w713276
          obtain ⟨π, σ, -, -, w084684, hπ⟩ :=
            w778486.erase d (d + n) (Fin k) (Q.j u) (Q.ε u.w482450) (Q.ε' u) (Q.extend u)
          obtain ⟨N, w595136, hN1⟩ := w264725 (Q.j u i) w
          have hclosed : v556251 (Q.ε u.w482450) {i' | Q.j u i' ∈ v108763 col (Q.j u i)} w := by
            refine ⟨N, w595136, ?_⟩
            rw [← w084684, ← map_pow, ((hπ w).1 _).2, hN1, map_one]
          convert hclosed using 2
          simp [v108763, hi]
        · push Not at w713276
          convert w076606 w265778.w246779.w649264 (Q.ε u.w482450) w using 2
          simp [w713276 _]
      · push Not at hT
        exact (w265778.w787261 k d Q.tow032377 u₀.1 L a β w469651.1).1 T hT
    refine ⟨hN, fun i i' h => ?_⟩
    by_contra w713276
    have hε := w824644 i i' (hgen hN i) h
    obtain ⟨-, v, -, w573381⟩ := Q.point u i
    have ht : col (Q.m u i) = col (Q.m u i') :=
      w399357 w469651.1.1 w469651.1.2.1 (hcol.2 _).1 (hcol.2 _).1
        ((hβ i).trans ((congrArg Prod.fst h).trans (hβ i').symm))
    exact w778486.w870055 (d + n) (Fin k) (Q.ε' u) (v108763 col (Q.m u i)) v (Q.m u i) (by simp [v108763])
      (Q.m u i') (by simp [v108763, ht]) (fun e => w713276 (hm e)) w573381 (hε.symm.trans w573381) (w264725 _ v)

end w439130.w705092.w494574.w561867
