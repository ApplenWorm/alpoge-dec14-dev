module

public import P.M85788
public import P.M26387
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M75375

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w911409 {p : ℕ} [Fact p.Prime] {v : w844553 p} {l : ℕ} (c : v608917 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem w343870 {p : ℕ} [Fact p.Prime] {v : w844553 p} {l : ℕ} {c : v608917 p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (w911409 c e)

theorem w596436 (w278090 : w740812) (w397562 : w544697) (w122847 : w898345) (fname : w560690)
    (w373597 : w075859) (w727902 : w854879) (w395860 : w694712) (w535681 : w929464) (w722228 : w347164)
    (hz : w268939) (w067950 : w115611) (w953461 : w876072) (w785608 : w820635) : w517719 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh w495259
  obtain ⟨i, w935669, w329077, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (v663444 l)).support))
  have w802658 : i ≠ 0 := fun e => w935669 (e ▸ Finset.mem_insert_self _ _)
  have w731994 : v i = 0 := by
    by_contra w713276
    exact w935669 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 w713276)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0 := fun l hl => by
    by_contra w713276
    exact w935669 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 w713276⟩)))
  obtain ⟨s, hs⟩ := w397562 p m i
  obtain ⟨w918091, hu', hi', w239453⟩ := w122847 p m g v i h0 hg0 hgh hu
  obtain ⟨w628036, e1⟩ := w278090 p m Ω κ X Λ s i v j hs h0 w731994 hu hj
  obtain ⟨w370869, e2⟩ := w278090 p m Ω κ X Λ s i (w988010 g v) j hs w918091 (hi' hgi) hu' hj
  have w059429 := w722228 lim w395860 w535681 hz w727902 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.tow585063 h g s i
    ((p : v608917 p) ^ (m + 1 - j) • v) hs w802658 (w911409 _ h0) (w911409 _ w731994) hg0 hgh
    (fun l hl => ⟨hgi l (w343870 hl), w495259 l (w343870 hl)⟩) w329077 hfix
  rw [w239453] at w059429
  have w369425 : w480725 (v642264 (v663444 i : w617383 p m) (m + 1 - j)) := .inl (w616680 _ _)
  have w891368 : w480725 (v657442 (v663444 i : w617383 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := w373597 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (w169362 hφ) e1
  replace e2 := congrArg (w169362 hφ) e2
  simp only [w169362, w322504.w127528] at e1 e2
  rw [← w169362, ← w169362, ← w169362, ← w169362, link _ w369425, link _ w891368] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(w953461 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [w059429] at e1
  refine w785608 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n w974735 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (w953461 p W h).2 n _ (hfix _ w974735) (hfix _ hdn)
      (w067950 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n w628036 w974735 hdn)
  · exact w067950 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n w370869 w974735 hdn

end w920300.w296662.w565755.v084879
