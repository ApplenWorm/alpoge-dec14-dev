import P.M66795

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

private theorem w857081 {α : Type} (q : α → Prop) (a b : w689164 α) :
    (a ⊓ b).v783589 q ↔ a.v783589 q ∧ b.v783589 q :=
  Iff.rfl

private theorem w541167 {α β : Type} (g : α → w689164 β) (c : ℕ) (hg : ∀ a, w756867 (g a) ≤ c)
    (x : w689164 α) : w756867 (x.v011456 g) ≤ c * w756867 x := by
  induction x with
  | atom a => simpa [w689164.v011456, w756867] using hg a
  | sup x y ih ih' =>
    simp only [w689164.v011456, w756867, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [w689164.v011456, w756867, Nat.mul_add]
    exact Nat.add_le_add ih ih'

private theorem w461949 {α : Type} (x₀ : w689164 α) (l : List (w689164 α)) :
    w756867 (w689164.v350108 x₀ l) = w756867 x₀ + (l.map w756867).sum := by
  induction l with
  | nil => simp [w689164.v350108]
  | cons a l ih =>
    simp only [w689164.v350108] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, w756867, ih]
    omega

private theorem w973445 {α : Type} (x₀ : w689164 α) (l : List (w689164 α)) :
    w756867 (w689164.v978533 x₀ l) = w756867 x₀ + (l.map w756867).sum := by
  induction l with
  | nil => simp [w689164.v978533]
  | cons a l ih =>
    simp only [w689164.v978533] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, w756867, ih]
    omega

private theorem w191645 {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => w689164.atom (f b)).map w756867).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, w756867]
    omega

section w816080
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : w816080) {V : Type} [Zero V]

private theorem w378179 :
    w756867 (G.w816080.M dep s : w689164 (G.v995607 dep V)) ≤ 2 * max (Fintype.card (G.w036615 dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.w036615 dep))
  rw [Finset.card_univ] at hlen
  unfold G.w816080.M
  split
  · simp only [w756867]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [w973445, List.map_map]
    have w990265 : (w756867 ∘ G.w816080.w142726 dep s (V := V) : G.w036615 dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [w990265, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : w756867 (G.w816080.w142726 dep s β : w689164 (G.v995607 dep V)) = 2 := rfl
    omega

private theorem w081460 : w756867 (G.w816080.v129527 dep s : w689164 (G.v995607 dep V)) =
    w756867 (G.w816080.M dep s : w689164 (G.v995607 dep V)) + 1 + Fintype.card (G.w036615 dep) := by
  have h := w461949 (w689164.atom (G.w816080.v036057 dep s 1 1 : G.v995607 dep V))
    ((Finset.univ : Finset (G.w036615 dep)).toList.map
      fun β => w689164.atom (G.w816080.w907786 dep β (s.A + s.ε * s.N)))
  rw [w191645, Finset.length_toList, Finset.card_univ] at h
  change w756867 (G.w816080.M dep s : w689164 (G.v995607 dep V)) + w756867 (w689164.v350108 _ _) = _
  rw [h]
  simp only [w756867]
  omega

private theorem w567075 (a : w439130.w667447 ι V) : w756867 (G.w816080.S dep s a) =
    w756867 (G.w816080.M dep s : w689164 (G.v995607 dep V)) + 1 + w756867 (G.w816080.v129527 dep s : w689164 (G.v995607 dep V)) := by
  cases a <;> rfl

private theorem w833476 (a : w439130.w667447 ι V) :
    w756867 (G.w816080.S dep s a) ≤ 5 * max (Fintype.card (G.w036615 dep)) 1 + 2 := by
  have := w378179 dep s (V := V)
  have := le_max_left (Fintype.card (G.w036615 dep)) 1
  rw [w567075, w081460]
  omega

end w816080

theorem w539704 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (G.w036615 dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.w036615 dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem w377767 : w759394 := by
  intro T s m h b x
  have hk := h.w049450.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.w470813)
  have w465220 : Fintype.card (G.w036615 T.dep) ≤ m ^ 2 :=
    (w539704 T.dep T.n fun l => (h.w049450.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.w470813) (hk.2.1.trans h.w470813)
  refine w541167 _ _ (fun a => ?_) x
  have := w833476 (V := w127686 T) T.dep s (G.w984794 (fun v => ((v, b) : w127686 T)) a)
  have := max_le w465220 hm
  omega

theorem w440872 : w278221 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold w439130.v922959.K at hK ⊢
  rw [w689164.w103885] at hK
  refine ⟨by rw [w461949, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (w857081 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((w689164.w902125 _ _).1 hf'.2).1⟩

end w403962.w300987
