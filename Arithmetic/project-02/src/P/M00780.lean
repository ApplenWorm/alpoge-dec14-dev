module
public import P.M01230
public import P.M56140
public import P.M34407
public import P.M94570

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w713741 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w110556 {G : ℕ → ℕ} (hG : w767388 G) (w890316 : v074912.v801307 G)
    (E : w198150) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, w854558 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, w913216 (w618655.w673006 m) W (a j)) (j : κ) :
    w854558 (G (G (w618655.w673006 m))) E.y (a j) :=
  (w890316 E (G (w618655.w673006 m)) ι).1 W (a j) (fun l ↦ w854558.mono (hG.1 (w618655.w046375 m)) (hW l))
    (w913216.mono (w713741 hG _).le (ha j))

theorem w004972 {G : ℕ → ℕ} (w864562 : w767388 G) (w890316 : v074912.v801307 G) (E : w198150)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, w854558 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, w913216 (w618655.w673006 m) W (a j)) (j : κ) :
    w854558 (w618655.w742150 G m) E.y (a j) :=
  w854558.mono (w864562.1 (w713741 w864562 _).le)
    (w110556 w864562 w890316 E W m hW a ha j)

theorem w737019 {G : ℕ → ℕ} (w864562 : w767388 G) (w890316 : v074912.v801307 G)
    (w531083 : v074912.v834387 G) (E : w198150) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, w854558 (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ w618655.w673006 m) (a : κ → E.K)
    (ha : ∀ j, w913216 (w618655.w673006 m) W (a j)) (y : E.K) (w072924 : w854558 (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ w618655.w742150 G m ∧
      (∀ j, v992012 (w618655.w742150 G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (w618655.w673006 m))
  have hf : w618655.w673006 m < G (w618655.w673006 m) := w713741 w864562 _
  have hf₂ : G (w618655.w673006 m) < g₂ := w713741 w864562 _
  have w575453 : m ≤ g₂ := (w618655.w046375 m).trans (hf.trans hf₂).le
  have w723505 : G m ≤ g₂ := (w864562.1 (w618655.w046375 m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have w745425 : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have w775877 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e w775877
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e w775877
  have w105903 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 w745425
  have w887369 : E.w889322 g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans w575453, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact w854558.mono w723505 w072924
      · obtain ⟨j, hj⟩ := hsub x.2
        change w854558 g₂ E.y (x : E.K)
        rw [← hj]
        exact w110556 w864562 w890316 E W m hW a ha j
  obtain ⟨H, hH, w954584, w387121⟩ := w531083 E g₂ (Option s) _ w887369 w578199
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    w908762 _ w105903 y H hH w387121
  refine ⟨L, fun j ↦ rename e (A j), hL.trans w954584.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact v992012.rename e (v992012.w668931 w954584 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end w387988.w607049.w782690
