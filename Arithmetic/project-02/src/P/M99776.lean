module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655
open MvPolynomial

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w721313 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    v992012 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

namespace v074912

private theorem w499395 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem w058427 : w418181 := by
  classical
  intro G G' hG w285542 w831082 g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      v992012 g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact w721313 hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact w721313 hg i
      · exact hρ i hi
  have h := w285542 ι F T ρ x (X l) (G g) hx (w831082 g ι _ hcard hf)
  rw [aeval_X] at h
  exact w968506 (w499395 hG g) h

end v074912
end w439130.V.w618655
