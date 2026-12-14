import P.M27980

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466
open w357961.w560388 (w689164)

def v811181 {A : v746865} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).v885041 x) - w530770 x.w219048 z.w219048

def w682172 : Prop := ∀ (A : v746865) (g : w354531 v642603) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  w175802.w862484 A m φ (w362792 A g U) (w362792 A g U') = w175802.w862484 A m φ U U'

def w979360 : Prop := ∀ (A : v746865) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * v811181 q Θ x) ≤
      (A.pl q).b T ((A.pl q).v885041 (x ⊞₂ Θ))

def v511044 : Prop := ∀ (A : v746865) (_ : v622112 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.w152852 w → A.w152852 Θ →
  w904492.w327685 w R → w904492.w327685 Θ R → 0 < N →
  v811181 q (m • Θ) (m • w) ≤ m * (A.v345744 q ((N : ℝ≥0) • w) Θ + m * w225675 Θ.w219048 ^ 2 / (2 * N))

def w980180 : Prop := w171972 → w998768
def w184091 : Prop := v739701 → w998768 → w930921

structure v426013 : Prop where
  w550517 : w930921
  t1 : v999912
  t2 : w074002
  w823203 : w561525
  w748634 : w276988
  w874698 : v206540
  w673434 : w811975
  t8 : w682172
  g1 : w979360
  g2 : v511044

theorem w992794 (c1 : v739701) (c2 : w171972) (w383179 : w980180) (w550517 : w184091) (t1 : v999912) (t2 : w074002) (w823203 : w561525) (w748634 : w276988)
    (w874698 : v206540) (w673434 : w811975)
    (t8 : w682172) (g1 : w979360) (g2 : v511044) : v426013 :=
  ⟨w550517 c1 (w383179 c2), t1, t2, w823203, w748634, w874698, w673434, t8, g1, g2⟩

end w439130.E.v307400
