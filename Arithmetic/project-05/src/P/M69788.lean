module
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w230808
open AlgebraicGeometry CategoryTheory w439130.V.w052580 w439130.v875870 w667230

variable {k : Type} [Field k] {V : w667230 k}

private theorem w096645 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    w078076 y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem w675946 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : w784698 y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (w151150.1 h)

private theorem w194428 {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem w370037 {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, w078076 y f) :
    ∃ e : ℕ, ∀ y ∈ U, w078076 y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (w877636 (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [w194428, w194428] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact w096645 hy a

theorem w766747 (U : V.X.affineOpens) (W : V.X → V.X.Opens) (w713276 : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, w078076 y (g a) ∧ w078076 y (c a) ∧ (w784698 y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → w078076 y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, w078076 y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := w713276
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ w485397 w507174 using hex
  have w477261 : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, w507174 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (w477261 ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨w096645 hy _, w096645 hy _,
      fun hu => w485397 _ (w675946 hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, w507174 (p a)⟩⟩
    exact w370037 hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (w485397 _ hy)

theorem w101437 {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, w078076 x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, w078076 y (f i) := by
  choose O w538510 hO using fun i => w911687 (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 w538510,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end w439130.v875870.w604267.w230808
