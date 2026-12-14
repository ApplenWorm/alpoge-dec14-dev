module
public import P.M66931
public import P.M24382

@[expose] public section

namespace w439130.w534333
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870

structure w486896 : Prop where
  w363672 : v651840.w089210
  closure : v651840.w995348
  dual : w866641
  monic : Field.w050876
  count : w874488.w919304
  trdeg : w930427
  basis : w394570
  evaluation : w892421

structure w836271 : Prop where
  sizes : w991617
  w574986 : w726879
  fraction : v668093
  w308158 : w930170
  descend : w353198
  w269525 : w843843
  w205107 : w524039
  conductor : v215566
  w595605 : w899844
  w541043 : w458701
  w816557 : w739132
  w340776 : w269567
  generator : w221525
  w922716 : w413123
  w050415 : w881213
  w001847 : w694430
  shadow : w441190
  round : w863332
  w492865 : w841388
  w776782 : w129071
  w927753 : w125046
  w630204 : w167865
  w563526 : w331877
  w295368 : w675116
  w342749 : w637777
  lang : w610643
  w602599 : w634635

theorem w873070 (k : v875870.w997902) (s : w175802) (a : w486896) (p : w836271) {G : ℕ → ℕ} (h₀ : w767388 G)
    (w344057 : w855058 G w704523) : w855058 (w126701 (w126701 G))^[99 ^ 0] fun H => w058635 H fun _ => True := by
  replace w344057 : w855058 G^[99 ^ 0] w704523 := w344057
  have w727006 : ∀ i, v074912.v602443 G^[99 ^ i] := fun i => (w344057.at h₀ i (Nat.zero_le i)).w505422.1
  have un := p.w595605 p.sizes p.fraction p.w308158 (p.w205107 a.w363672 a.closure) p.conductor
  have ce := h₀.w858901 0 fun _ h => k.w810432 _ _ h
  have w326395 := h₀.w858901 0 fun _ h => k.transfer _ _ h (w727006 0) (w344057.at h₀ 0).w505422.2.2.2.2.2.2.1
  have w097175 := h₀.w858901 0 fun _ h => a.monic _ _ h (w727006 0)
  have re := h₀.w858901 0 fun _ h => p.w340776 p.sizes _ _ h (w727006 0)
  have pt := h₀.w858901 1 fun _ h => s.w629916 s.w683356 _ _ h (w727006 1) (w326395.at h₀ 1)
  have ge := h₀.w858901 1 fun _ h => p.generator p.sizes a.dual _ _ h (w727006 1) (w097175.at h₀ 1)
  have sh := h₀.w858901 2 fun _ h => p.shadow _ _ h (w727006 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have w537118 := h₀.w858901 2 fun _ h => p.w922716 p.sizes p.w574986 p.fraction p.w308158 p.descend
    p.w269525 un p.w541043 _ _ h (w727006 2) (ge.at h₀ 2)
  have st := h₀.w858901 3 fun _ h => p.w050415 p.w574986 p.w816557 _ _ h (w727006 3) (re.at h₀ 3) (w537118.at h₀ 3)
  have w036286 := h₀.w858901 4 fun _ h => p.w001847 p.w816557 _ _ h (w727006 4) (re.at h₀ 4) (st.at h₀ 4)
  have w723876 := h₀.w858901 (P := fun H => w058635 H (· = 1)) 5 fun _ h =>
    p.round _ _ h (w727006 5) (sh.at h₀ 5) (w036286.at h₀ 5)
  exact h₀.w126701.w049585 fun _ h => p.w492865 s.w683356 _ _ h ((w723876.next h₀).at h₀.w126701 0)

theorem w039100 (k : v875870.w997902) (s : w175802) (q : w604267.w463533) (a : w486896) (p : w836271) {H : ℕ → ℕ} (h₁ : w767388 H)
    (w344057 : w855058 H^[99 ^ 0] w704523) (fr : w855058 H^[99 ^ 1] w604267.w140078)
    (w723876 : w855058 H^[99 ^ 0] fun H => w058635 H fun _ => True) :
    (w386600 (w126701 H) ∧ w910345 (w126701 H) ∧ w052580.w513902 (w126701 H)) ∧
      (w855058 H^[99 ^ 0] v879065.w363823 → w534333.w622430 (w126701 H) ∧ w625251 (w126701 H)) := by
  have w727006 : ∀ i, v074912.v602443 H^[99 ^ i] := fun i => (w344057.at h₁ i (Nat.zero_le i)).w505422.1
  have ce := h₁.w858901 0 fun _ h => k.w810432 _ _ h
  have w326395 := h₁.w858901 0 fun _ h => k.transfer _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.1
  have hs := h₁.w858901 0 fun _ h =>
    k.sections _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.2.1 (w344057.at h₁ 0).w616154
  have w603763 := h₁.w858901 0 fun _ h => p.w563526 s.w683356 _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.1
  have pt := h₁.w858901 1 fun _ h => s.w629916 s.w683356 _ _ h (w727006 1) (w326395.at h₁ 1)
  have gp := h₁.w858901 1 fun _ h => p.w630204 _ _ h (w727006 1) (ce.at h₁ 1) (w344057.at h₁ 1).w505422.2.2.2.2.2.2.2.1
  have w665339 := h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).2 (w344057.at h₁ 1).w722752
  have pa := h₁.w858901 2 fun _ h => q.w263741 s.w683356 _ _ h (w727006 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have w425014 := h₁.w858901 3 fun _ h => p.w776782 s.w683356 _ _ h (w727006 3) (pa.at h₁ 3) (w723876.at h₁ 3)
  have fa := h₁.w858901 4 fun _ h => p.w927753 s.w683356 _ _ h (w727006 4) (w603763.at h₁ 4) (pa.at h₁ 4) (w425014.at h₁ 4)
  have hg := h₁.w858901 5 fun _ h => p.w295368 s.w683356 a.count _ _ h (w727006 5) (w603763.at h₁ 5) (fa.at h₁ 5)
  have w356495 := h₁.w858901 6 fun _ h => (p.w342749 _ _ h (w727006 6) (w603763.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (w665339.at h₁ 6)
  have lv := h₁.w858901 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (w356495.at h₁ 7)
  have w283160 := h₁.w858901 8 fun _ h => p.w602599 a.trdeg a.basis a.evaluation q.base _ _ h (w727006 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → w855058 H^[99 ^ i] P → P (w126701 H) := fun hi h => h _ (h₁.w111181 hi)
  refine ⟨⟨top (by norm_num) w356495, top (by norm_num) lv, top (by norm_num) w283160⟩, fun w771921 => ?_⟩
  have fs := h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).1 (w771921.at h₁ 1)
  have w326395 := h₁.w858901 6 fun _ h => (p.w342749 _ _ h (w727006 6) (w603763.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.w858901 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (w326395.at h₁ 7)
  exact ⟨top (by norm_num) w326395, top (by norm_num) lt⟩

theorem w034730 (k : v875870.w997902) (k' : w329409.w997902) (l : w329409.w836271) (s : w175802) (q : w604267.w463533)
    (a : w486896) (p : w836271) (w : w211980) (e : w313652) : w451509 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, w767388 G → w855058 G P → w855058 (w126701 (w126701 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.w464388 b).trans (h₀.w126701.w464388 b)).trans (h' b)
  have weak := w039100 k s q a p w.1.w126701.w126701 (up w.1 w.2.2)
    (w604267.w955460 k' l q w.1 fun _ h => (w.2.2 _ h).w505422.1) (w873070 k s a p w.1 w.2.2)
  have w771921 := w039100 k s q a p e.1.w126701.w126701 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (w604267.w955460 k' l q e.1 fun _ h => (e.2.2 _ h).weak.w505422.1)
    (w873070 k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold w451509 w534333.w704379 w534333.w958404
  rw [three, three]
  exact ⟨⟨k.w617252 _ (k.w617252 _ (k.w617252 _ w.2.1)), weak.1⟩,
    k.w617252 _ (k.w617252 _ (k.w617252 _ e.2.1)), w771921.2 (up e.1 fun _ h => (e.2.2 _ h).w722752)⟩

end w439130.w534333
