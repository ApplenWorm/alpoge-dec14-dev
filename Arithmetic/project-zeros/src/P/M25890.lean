module

public import P.M08952
public import P.M38890
public import P.M61067

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w153343 {A : v746865} (h : w230002 A) (ℓ : Nat.Primes) {x x' : w142571 v642603} (hx : x.v818032)
    (hx' : x'.v818032) : dist ((A.pl ℓ).v885041 (A.F x)) ((A.pl ℓ).v885041 (A.F x')) = dist (A.F x).w219048 (A.F x').w219048 := by
  have hex : ∀ {a b : A.M.F}, w454377.w179162 A a → w454377.w179162 A b → ∀ c c',
      (A.pl ℓ).w199037 (a.step c ⊔ b.step c') = (A.pl ℓ).w199037 (a.step c) ⊔ (A.pl ℓ).w199037 (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.w922226] using e
  have ha : w454377.w179162 A (A.F x).w219048 := fun c => w454377.w383517 hx _
  have hb : w454377.w179162 A (A.F x').w219048 := fun c => w454377.w383517 hx' _
  show dist ((A.pl ℓ).w893878 (A.F x).w219048) ((A.pl ℓ).w893878 (A.F x').w219048) = _
  have w994276 : ∀ y z : A.M.F, dist ((A.pl ℓ).w893878 y) ((A.pl ℓ).w893878 z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).w905990.dist_le_mul y z
  refine le_antisymm (w994276 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, w015032⟩ := w454377.w020530 (A.pl ℓ).w136977 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, w271599⟩ := w454377.w020530 (A.pl ℓ).w136977 hb (ε := ε / 4) (by positivity)
  have e := w454377.w988983 (A.pl ℓ) fa fb (hex pa pb)
  have l1 := w994276 (A.F x).w219048 a'
  have w079641 := w994276 (A.F x').w219048 b'
  have t1 := dist_triangle4 (A.F x).w219048 a' b' (A.F x').w219048
  have t2 := dist_triangle4 ((A.pl ℓ).w893878 a') ((A.pl ℓ).w893878 (A.F x).w219048) ((A.pl ℓ).w893878 (A.F x').w219048)
    ((A.pl ℓ).w893878 b')
  have c1 := dist_comm ((A.pl ℓ).w893878 a') ((A.pl ℓ).w893878 (A.F x).w219048)
  have c2 := dist_comm b' (A.F x').w219048
  linarith

end w883580
