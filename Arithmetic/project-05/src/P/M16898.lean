module
public import P.M79385
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892.w444178
open MvPolynomial w439130.V.w618655

private theorem w904455 (S : w192698) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (w607049.w809924 θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [w607049.w809924]
  | add p q hp hq => simp only [w607049.w809924, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w607049.w809924, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem w438028 {G : ℕ → ℕ} (hG : v074912.v602443 G) (w048693 : w767388 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ w854558 m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ w854558 m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.v080867 a o ξ D ∈ L ∧ w854558 (G^[2] m) y (S.ω.v080867 a o ξ D) := by
  obtain ⟨_, w196031, -⟩ := id hS
  choose q hq w221290 using fun l => w196031.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.v080867 a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, w473788.v080867]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← w221290 l, w904455]
    rfl
  have w188908 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := w196031.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (w048693.2 m)
  have hQb : v992012 (G m) Q := by
    have h := v992012.v078602 Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (w721313 _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (w048693.v269580 m).le
  refine ⟨hQ ▸ w561725 L w w188908 Q, ?_⟩
  refine ((hG.2.1 : v074912.v801307 G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, w002415 _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (w192698.w794694 S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end w387988.w430892.w444178
