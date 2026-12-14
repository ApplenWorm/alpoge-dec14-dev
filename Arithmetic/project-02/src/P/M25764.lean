import P.M28213

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w494574.w561867
open w823593

private lemma w008940 {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma w166016 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (w008940 ha hx hx' le_rfl) (w008940 ha hx' hx le_rfl)

private lemma w116920 {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, w828779 y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => w008940 ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma w040070 {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => w166016 ha (h p) (h' p)

private lemma w488469 {D : ℕ} (R : v352400 D) (b : v114827 D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem w452770 : w479390 := by
  intro w265778 k d n Q u₀ L a β w469651
  obtain ⟨w191674, w167635⟩ := w469651
  obtain ⟨ha, hβ, -⟩ := id w191674
  choose tm htm w116073 using w167635
  obtain ⟨-, O₁, w465270, w725415⟩ := w265778.w787261 k d Q.tow032377 u₀.1 L a β w191674
  set O₂ : Set (w490443 k (d + 2) n) := ⋂ i, (fun w : w490443 k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have w571488 : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have w407711 : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, w116073 i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds w465270)
    (w571488.mem_nhds w407711), fun u hu => ?_⟩
  obtain ⟨w930668, ⟨-, w479071⟩, hc₀⟩ := w725415 u.w482450 hu.1
  have w015246 : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨w116920 ha _ (w488469 _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨w930668 i, (w479071 i).1, ?_⟩
      rw [Q.branch]; exact (w479071 i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, w015246 i⟩
  have hj : w291932 Q.R u.w482450 L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = w930668 := w040070 ha (fun i => hj.2 i |>.2) fun i => (w479071 i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [w166016 ha (hcol _).2 (w015246 i)]; exact (w116073 i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end w439130.w705092.w494574.w561867
