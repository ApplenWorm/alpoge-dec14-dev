import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V.w618655
open Fintype (card)

theorem w164562 : w388015 := by
  intro hL σ ι _ F a N B b k ha hF
  have w462571 : ∀ i, v992012 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have w728137 : v992012 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => w462571 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha w728137

end w439130.w078010
