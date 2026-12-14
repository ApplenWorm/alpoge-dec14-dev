import P.M30414

namespace w439130.w893729.Val.w134461

open w902588

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w826404 (P : w877358 k K) {m n : ℤ} {a : K} (h : P.v494659 n a) (hmn : m ≤ n) : P.v494659 m a := by
  unfold w877358.v494659 at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem w740290 [w030724 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := w030724.w026728 (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have w795580 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x w795580
  exact hx c hc.symm

variable [w030724 k K] (L : w325526)
include L

theorem w133803 (P : w877358 k K) (c : k) : P.v494659 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.w041664 k K P c hc).ge

theorem w784327 (P : w877358 k K) {c : k} (hc : c ≠ 0) : ¬P.v494659 1 (algebraMap k K c) := by
  unfold w877358.v494659
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.w041664 k K P c hc] at h
    exact absurd h (by norm_num)

theorem w621548 (P : w877358 k K) {n : ℤ} {a : K} (h : P.v494659 n a) : P.v494659 n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.w633397 k K P _ _ ((map_ne_zero _).mpr h1) ha, L.w041664 k K P _ h1, zero_add]
  exact h

theorem w305260 (P : w877358 k K) {n : ℤ} {a b : K} (ha : P.v494659 n a) (hb : P.v494659 n b) :
    P.v494659 n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.w252861 k K P n a _ ha (w621548 L P hb)

theorem w130023 (P : w877358 k K) (x : K) {c c' : k} (h : P.v494659 1 (x - algebraMap k K c))
    (h' : P.v494659 1 (x - algebraMap k K c')) : c' = c := by
  by_contra w713276
  have hd := w305260 L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact w784327 L P (sub_ne_zero.mpr (Ne.symm w713276)) hd

end w439130.w893729.Val.w134461

namespace w439130.w893729.Val

open w902588 w134461

theorem w710038 : w911022 := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (w877358 k K) := L.w807625 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.w438562 k K X.x hnc).1
  refine ⟨w740290 X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.w907986 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro w937357
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have w472461 : ∀ c : k, y.v121985 (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.v494659 (-1) (X.x - algebraMap k K c) :=
        w305260 L y (hb.inf y) (w826404 y (w133803 L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply w937357
      have h0 : y.v494659 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.w252861 k K y 0 _ _ h0 (w133803 L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, w472461⟩
    have := hK 1 0 one_ne_zero (by simpa using (w472461 0).trans_ne (by norm_num))
    have h0 := w472461 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.v494659 0 (X.x - algebraMap k K c) := w826404 y hc (by norm_num)
    have hx : y.v494659 0 X.x := by
      have := L.w252861 k K y 0 _ _ hc0 (w133803 L y c)
      rwa [sub_add_cancel] at this
    have w107972 : y.val X.x = c := by
      have hex : ∃ c' : k, y.v494659 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold w877358.val
      simp only [hex, ↓reduceDIte]
      exact w130023 L y X.x hc (Classical.choose_spec hex)
    have w065186 : 1 ≤ y.v121985 (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have w169777 : X.K y = y.v121985 (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, w107972, w169777, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (w107972 ▸ hb.w444202 y hx hK0)
    · have h0 : y.v494659 0 (X.x - algebraMap k K c') := by
        have := w305260 L y hx (w133803 L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (w130023 L y X.x hc (Or.inr (by omega)))

end w439130.w893729.Val
