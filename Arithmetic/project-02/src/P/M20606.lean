module
public import P.M33139
public import P.M66433

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial TrivSqZeroExt

theorem w195353 : w732178 := by
  intro k _ r ι ρ T o e h0
  refine ⟨w732178.w213176 T h0, ?_⟩
  have hex : ∀ b, ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, T.w449565 b →
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.w300491 (DualNumber R)),
        T.w588642 P b (fun l => inl (x l) + inr (y l)) → T.w588642 Q b (fun l => inl (x l)) →
        T.w588642 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
    intro b
    by_cases hb : T.w449565 b
    · obtain ⟨c, hc⟩ := w732178.w292467 T h0 hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose c₀ hc₀ using hex
  let N : ℕ := Finset.univ.sup fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree
  have hN : ∀ b a l, (c₀ b a l).totalDegree ≤ N := fun b a l =>
    Finset.le_sup (f := fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree)
      (Finset.mem_univ (b, a, l))
  choose C w998302 w365116 using fun a b l : Fin (r + 1) => w810767 (c₀ b a l) b N (hN b a l)
  refine ⟨N + 1, fun a b l => X b * C a b l - if l = b then ∑ j, X j * C a b j else 0, ?_, ?_, ?_⟩
  · intro a b l
    refine IsHomogeneous.sub ?_ ?_
    · simpa [add_comm] using (isHomogeneous_X k b).mul (w998302 a b l)
    · split_ifs
      · exact IsHomogeneous.sum _ _ _ fun j _ => by simpa [add_comm] using (isHomogeneous_X k j).mul (w998302 a b j)
      · exact isHomogeneous_zero _ _ _
  · intro a b
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_eq_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro R _ _ b x y P Q hP hQ
    by_cases hb : T.w449565 b
    swap
    · exact w732178.w235101 T hP hb _ _ _
    have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (T.w400288 hQ).1
    have hyb : y b = 0 := by simpa using congrArg TrivSqZeroExt.snd (T.w400288 hP).1
    refine w732178.w581839 T (hc₀ b hb R x y P Q hP hQ) (funext fun a => ?_)
    have h : ∀ l, aeval x (X b * C a b l - if l = b then ∑ j, X j * C a b j else 0) * y l =
        aeval x (c₀ b a l) * y l := by
      intro l
      by_cases hl : l = b
      · subst hl; simp [hyb]
      · simp [hl, hxb, w365116 a b l R x hxb]
    simp only [h]

end w387988.w430892
