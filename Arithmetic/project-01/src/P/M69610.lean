module
public import P.M79652
public import P.M62924

@[expose] public section

namespace w439130.v875870

open AlgebraicGeometry TopologicalSpace w439130.V.w052580 w667230

namespace w064737

variable {k : Type} [Field k] {V : w667230 k}

private theorem v959148 (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro w512847 hη
    refine w512847 (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem w110041 (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, w784698 y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := w911687 (w760595 (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := w911687 (w760595 (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem v241572 (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, w784698 x f := by
  choose U w250953 hU using w110041 (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (v959148 _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (w250953 f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem v843634 (D : V.v211053) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.v843634 ⊆ Z := by
  obtain ⟨U, w250953, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', w424327, hU'⟩ := w110041 (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (v959148 _).2 fun hη => hη ⟨w250953, w424327⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.w707000 _) y hyU.2
    have hy0 := D.w707000 y
    have w458178 := D.w707000 (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.v308409

private theorem v005054 (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (w512847 : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (v959148 _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (v959148 _).1 (w512847 i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end w064737

open w064737 in
theorem w299733 : w064737 := fun _ _ _ =>
  ⟨v241572, v843634, v005054⟩

end w439130.v875870
