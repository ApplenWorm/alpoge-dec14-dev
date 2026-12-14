module
public import P.M60167
public import P.M37153
public import P.M37705
public import P.M09677
public import P.M72393
public import P.M92914
public import P.M57295
public import P.M96960
public import P.M76317
public import P.M78295
public import P.M48801
public import P.M15187
public import P.M94730

@[expose] public section

namespace w439130.w611278

open w960567

private lemma w347632 {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < w100754 L B B' g := by
  unfold w100754
  positivity

theorem w753499 : w505388 := by
  intro w512847 hC hI w324494 L B B' c hL hc hB hB' g
  refine ⟨w347632 (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (w334601 w049857) w324494
    w677155 w049857 w300926
    w766040
    (w260579 w124467 w064038)
    w168237 g M hM ((hL g).2 M hM hL')
    (w512847 w998996 w317927 w049857 g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC w998996 w317927 w049857
      w186764 g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end w439130.w611278
