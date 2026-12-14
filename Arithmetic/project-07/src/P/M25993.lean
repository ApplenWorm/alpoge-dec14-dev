module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655.v074912
open MvPolynomial

private theorem w586498 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 hee hb, hz⟩

private theorem w854326 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have w462571 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have w926297 := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem w058427 : w418181 := by
  classical
  intro G G' hL w285542 w831082 g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, v992012 g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact w586498 hg (w854326 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using w586498 hg (w854326 i)
      · simpa [hi] using hρ i hi
  have key := w285542 ι F T ρ x (X l) (G g) hx (w831082 g ι _ hcard hb)
  rw [aeval_X] at key
  exact w968506 ((w759716 hL.1 g).trans (hL.2 g)) key

end w439130.V.w618655.v074912
