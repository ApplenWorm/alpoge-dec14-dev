module

public import P.M40657

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w021891
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w902865 {u u' x t : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (hx : w560912.w746031 u u' x) (ht : w560912.w746031 u u' t) (e : w530770 (S.v040221 x) (S.v040221 t) = w530770 x t) :
    w530770 (S.v040221 x) (S.v040221 (t ⊞₂ u)) = w530770 x (t ⊞₂ u) := by
  obtain ⟨kt, -, w022064⟩ := w965826 S hu hu' w339905 ht
  obtain ⟨w349351, w899098, -⟩ := w965826 S hu hu' w339905 hx
  rw [w022064, (w382473 S hu hu' w339905).w828581 kt w349351, w339905.w828581 ht hx, e, w899098]

theorem w500376 {n n' : h.W.M.F} (w339905 : w560912.w880964 n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, w560912.w746031 n n' (u i)) → w560912.w746031 n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => w339905.w906249 0
  | a :: l, hl => w339905.w867545 (hl a List.mem_cons_self)
      (w500376 w339905 u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem w326499 {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, v690086.w950391 h (u i) ∧ v690086.w950391 h (u' i) ∧ w560912.w880964 (u i) (u' i) ∧
      w560912.w746031 (u i) (u' i) x ∧ ∀ j ∈ l, w560912.w746031 (u i) (u' i) (u j)) →
    w530770 (S.v040221 x) (S.v040221 ((l.map u).foldr (· ⊞₂ ·) 0)) = w530770 x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', w339905, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w360789]
      exact (w965826 S hu hu' w339905 hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', w339905, hx, hj⟩ := hl a List.mem_cons_self
      have ht : w560912.w746031 (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        w500376 w339905 u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := w326499 u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, w042049, w182631, w682313⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, w042049, w182631, fun j hj' => w682313 j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, w661912 (u a)]
      exact w902865 S hu hu' w339905 hx ht ih

theorem w562090 {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, v690086.w950391 h (u i) ∧ v690086.w950391 h (u' i) ∧ w560912.w880964 (u i) (u' i) ∧ w560912.w746031 (u i) (u' i) x ∧
      ∀ j ∈ s, w560912.w746031 (u i) (u' i) (u j)) :
    w530770 (S.v040221 x) (S.v040221 (w381257 s u)) = w530770 x (w381257 s u) := by
  unfold w381257
  refine w326499 S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, w042049, w182631, w682313⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, w042049, w182631, fun j hj => w682313 j (Finset.mem_toList.1 hj)⟩

end w920300.w379801.w021891

end
