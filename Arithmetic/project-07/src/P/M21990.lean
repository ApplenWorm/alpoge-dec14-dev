module
public import P.M63776
public import P.M98464
public import P.M91104

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open w351061 MvPolynomial w439130.V.w618655 w439130.V.v651840
open Fintype (card)

private def w475069 {E : w198150} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem w833966 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem w693919 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem w034037 {E : w198150} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : w014991 E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    w014991 E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (w968506 hg hs)

private theorem w681408 {E : w198150} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.w889322 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : w854558 m E.y (w475069 c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact w968506 (by omega) (hF.2.2 i)
  · exact w968506 (by omega) (v074912.w358923.w731864 E.y j)

private theorem w360724 {E : w198150} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.w889322 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.w889322 m (w475069 c s) := by
  refine ⟨hF.1.trans (by omega), ?_, w681408 hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem w660044 {E : w198150} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.w889322 g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.w889322 m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (w475069 c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact w968506 (by omega) (v074912.w358923.w731864 E.y a)
    · exact w681408 hF hm s l

private theorem w790877 {E : w198150} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (w475069 c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem w838418 {E : w198150} {γ : Type} (c : γ → E.K) :
    gen (w475069 c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem w534539 {E : w198150} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (w475069 c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (w475069 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem w327913 {E : w198150} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (w475069 c s)) (E.y a)) :
    gen (w475069 c (insert a s)) ≤ w685470 (gen (w475069 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact w208048 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact w544211.2 ha
    · exact w208048 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem w592472 {E : w198150} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : w854558 g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, w152520, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact w152520 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using w428092))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem w891969 : w285942 := by
  intro G G' w513829 hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : w767388 G := w513829.1
  have hlt : ∀ x, x < G x := w833966 hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        w014991 E O strict D₁ (gen (w475069 c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, w034037 hB (w838418 c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ w845092 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have w534591 : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, w731726, hB₁⟩ := ih (G (G ℓ)) (w845092.trans (h1.trans h2)) w534591
      by_cases halg : IsAlgebraic (gen (w475069 c s)) (E.y a)
      · refine ⟨D₁, w731726, ?_⟩
        have hC := hA E O ℓ _ (w475069 c s) hq (w360724 hF w845092 s) strict D₁ (w034037 hB₁ le_rfl h2)
        exact w034037 hC (fun x hx => w544211.1 (w327913 c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (w475069 c s) hq (w360724 hF (w845092.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, w027689, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (w475069 c s))
          (w660044 hF w845092 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (w027689 x (w790877 c s hx)).trans (w731726 x hx),
          w034037 hB₂ (w534539 c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := w693919 hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have w832365 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := w693919 hG g
          simp only [Function.iterate_one] at w832365
          omega)
      _ = w126701 G g := rfl
      _ ≤ G' g := by simpa using w513829.2 g
  obtain ⟨D₁, w731726, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (w475069 c Finset.univ) hq (w360724 hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, w731726, fun f _ hf => hC f ?_ (w968506 (by omega) hf)⟩
  exact w592472
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end w439130.V.w214750.v518328
