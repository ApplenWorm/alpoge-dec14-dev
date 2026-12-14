module
public import P.M53876

@[expose] public section

noncomputable section
namespace w439130.v262029.w451509.w402570
open w313156 NumberField Height MvPolynomial Module w439130.V.v878938 w439130.V.w618655

namespace w113736

private theorem w154341 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end w113736

open w113736 in
theorem w650426 : w316042 := by
  intro w285893 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 w557112 w573381 w447984
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : w439130.V.w402570.v475981 S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    w285893 S d _ _ _ (by positivity) (w154341 hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, w557112, w573381, w447984⟩

end w439130.v262029.w451509.w402570
