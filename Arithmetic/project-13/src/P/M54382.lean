import P.M87570
import P.M25788
import P.M12451
import P.M71569

namespace w439130.V.v817492
open w439130.V.w618655 w439130.V.w618655.v477383

def w066587 : Prop := w564828.w877623 v285448 (w873140.w761092 w873140.w257939) → w872128 w949398 →
  w426908 w475745
def w516184 : Prop := v621234.w309416 → w846084.w711835 → ∀ a G G', v155653 a G G' → w727102 a G'

def v538031 (a i : ℕ) : ℕ → ℕ := (w522146 a)^[9 ^ i]

variable {a i j : ℕ}

theorem w818837 (w727006 : w575420) {G : ℕ → ℕ} (h : ∀ b, v538031 a (i + 1) b ≤ G b) : v155653 a (v538031 a i) G :=
  ((w727006 a).2.2 _ (w727006 a).1).2.2.2 i G h

theorem w647303 (w727006 : w575420) (h : i < j := by norm_num) : v155653 a (v538031 a i) (v538031 a j) :=
  w818837 w727006 fun b => ((w727006 a).2.2 _ (w727006 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure w066070 : Prop where
  w727006 : w575420
  w127987 : w275595
  w926195 : w627152
  w166170 : w066587
  wide : w455966
  w652370 : w544675
  w729032 : w434309
  w129731 : w100131
  root : w279314
  trace : w892539
  w833226 : w606916
  cover : w469761
  w030589 : w516184
  w817967 : w339330
  vanishing : w877773
  components : w657308
  one : w391134
  norm : w670475
  taylor : w135773
  family : w407048
  w721013 : w426908 w046860
  formula : w312931

theorem w414392 (s : w066070)
    (w166170 : w564828.w877623 v285448 (w873140.w761092 w873140.w257939)) (pass : w872128 w949398)
    (clear : v621234.w309416) (elim : w846084.w711835) (lifts : w080762) (sizes : v756704.w124178) (a : ℕ) :
    w855058 (v538031 a 7) (w517102 a) := by
  have up : ∀ i j, i < j → v155653 a (v538031 a i) (v538031 a j) := fun _ _ h => w647303 s.w727006 h
  have leaf : ∀ {P}, w426908 P → ∀ j, P (v538031 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have w609506 : ∀ b Q, v538031 a 2 (b + Q) ≤ (Q + 2) ^ v538031 a 2 b := fun b Q => by
    have := s.w127987 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.w166170 w166170 pass) 0)
  have st := s.w652370 a _ _ (up 2 3 (by norm_num)) w609506 wi (leaf s.w926195.algebra 1) (leaf s.w926195.short 1)
    (leaf s.w926195.w156835 1)
  have w845128 := s.w729032 a _ _ (up 3 4 (by norm_num)) (leaf s.w926195.w378697 2) (leaf s.w926195.w156835 2) st
  have w425014 := s.w129731 a _ _ (up 4 5 (by norm_num)) w845128 (leaf s.w926195.merge 3) (leaf s.w926195.w215121 3)
    (leaf s.w926195.input 3) (leaf s.w926195.w156835 3) (leaf s.w926195.height 3)
  have w723876 := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.w833226 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) w723876)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.w926195.weights 4) (leaf s.w926195.base 4) de w425014
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.w817967 a _ _ (up 1 3 (by norm_num)) w723876)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.w817967 a _ _ (up 1 2 (by norm_num)) w723876))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.w926195.w518335 0))
    (s.w030589 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (w818837 s.w727006 h) fa (leaf s.w721013 5) pr

theorem w349469 (initial : w684324) (linear : w573378) (w907641 : w971137)
    (w518335 : w184760) (w951026 : w503573) (w096544 : w415990) (order : w529402)
    (w667821 : w665074) (tensor : w255216) : w694892 ∧ w579700 :=
  ⟨w951026 (w518335 linear),
    tensor (w096544 linear initial) (order linear initial (w518335 linear)) w907641 (w667821 linear initial)⟩

end w439130.V.v817492
