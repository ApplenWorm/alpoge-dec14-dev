module
public import P.M96793

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

theorem w294349 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (w809924 θ q) := by
  unfold w809924
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

theorem w904455 {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval x (w809924 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  have h : ((fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) ∘ some) = x := rfl
  rw [w294349 θ q (fun o => o.elim (algebraMap k L θ) x) rfl, h]

end w387988.w607049
