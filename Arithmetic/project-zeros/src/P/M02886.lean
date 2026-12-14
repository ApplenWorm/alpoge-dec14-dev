module

public import P.M78548
public import P.M95453
public import P.M28404
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M56929
public import P.M75316
public import P.M36749
public import P.M68071
public import P.M62551
public import P.M90102
public import P.M10674
public import P.M28661
public import P.M23717
public import P.M88747
public import P.M61418

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w268939
open w080701 w816222 w703576

variable {p m : ℕ}

theorem w461981 (l : ℕ) : (hyp (1 : w234091 p m) l ⊓ low p m (l + 1) : w943200 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, w804277.w528877, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem w038213 {l k : ℕ} (hk : l + 1 ≤ k) : (v663444 k : w617383 p m) ∈ hyp (1 : w234091 p m) l := by
  rw [w804277.w528877]
  simp [Finsupp.single_apply]
  omega

end w268939

open w080701 w816222 w703576 w268939 in
theorem w051482 : w268939 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := w357546 ι (v663444 l : w617383 p m)
  set I₀ := w490805 (p ^ (m + 1)) ι l
  set B := w381257 (Finset.range l) fun k => S.co (w868153 U) lam (m + 1) (w357546 ι (v663444 k : w617383 p m))
  have w644512 := w169297 S ok.pf (w575947 (ι := ι) (m := m) l) lam
  have w769438 : DependsOn E ({w573943 p m ι l} : Finset v642603) := w108994 (Finset.mem_singleton_self _)
  have w490702 := w122478 (fun k => w169297 S ok.pf (w575947 (ι := ι) (m := m) k) lam) l
  have w118882 := w796235 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : w490805 (p ^ (m + 1)) ι (l + 1) = {w573943 p m ι l} ∪ I₀ := by
    rw [w079041, Finset.union_comm]
    simp [w773382]
    rfl
  have w821279 : Disjoint ({w573943 p m ι l} : Finset v642603) I₀ := by
    simpa [w773382] using (w951611 (ι := ι) (p ^ (m + 1)) l).symm
  have w797486 : I₀ ⊆ w490805 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have w731245 := (w118882.w658189 (w866709 _)).mono w797486
  have w655837 := (w490702.2.w658189 (w866709 _)).mono w797486
  have w690391 := (w458115 (Nat.lt_succ_self l) w644512.2).w658189 (w866709 _)
  have w257070 := (w866599 (W := W) ⟨_, w866709 I₀⟩).w658189 (w866709 I₀) |>.mono w797486
  have swap := (w986775 (w189271 (ι := ι) (m := m) l) w019281 w644512.1 (by rw [w305512]; exact w644512.1)
    ((w140289 _).1.zero) w644512.2 w118882 w490702.2).2.2
  rw [w305512, w305512] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l) =
      S.co (w868153 U) lam (m + 1) E ⊞₂ lam • w457746 W {w573943 p m ι l} := by
    rw [S.w710041 ok (d := l + 1) fun k hk => w038213 hk, w461981, w911996.w379132,
      S.w877366 ok (Nat.lt_succ_self l), range,
      w032158 w731245 ((w070183 _).1.box _ w690391 _ w655837), swap, w979680 S ok.pf ok.le l,
      ← w032158 w690391 ((w070183 _).1.smul lam _ w257070), ← w658576, w841144 w821279, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (w070183 _).1.box _ (w644512.2.w658189 w769438) _ ((w070183 _).1.smul lam _ (w114564.w732726 _))

end w920300.w296662.w565755
