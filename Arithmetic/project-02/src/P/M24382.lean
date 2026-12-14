module
public import P.M30898
public import P.M29925

@[expose] public section

namespace w439130.v875870.w604267
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580

structure w463533 : Prop where
  w995619 : w825710
  comap : w313304
  base : w090592
  w973454 : w631147
  w055822 : w276642
  generators : w463130
  w122657 : w230808
  w667054 : w713173
  w263741 : w779998
  w395759 : w753611
  w141189 : w539281
  w140197 : w864754

theorem w955460 (k : w329409.w997902) (l : w329409.w836271) (p : w463533) {G : ℕ → ℕ} (h₀ : w767388 G)
    (w727006 : w855058 G v074912.v602443) : w855058 (w126701 (w126701 G))^[99 ^ 1] w140078 := by
  replace w727006 : w855058 G^[99 ^ 0] v074912.v602443 := w727006
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have w951349 := l.pole (l.finite k.pole l.place)
  have ce := h₀.w858901 0 fun _ h => k.w810432 _ _ h
  have w723876 := h₀.w858901 0 fun _ h => k.root _ _ h (w727006.at h₀ 0)
  have m768693 := h₀.w858901 0 fun _ h => k.minpoly _ _ h (w727006.at h₀ 0)
  have fa := h₀.w858901 1 fun _ h => k.factor _ _ h (w727006.at h₀ 1) (w723876.at h₀ 1)
  have al := h₀.w858901 1 fun _ h => l.w363672 w951349 _ _ h (w727006.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have w233073 := h₀.w858901 2 fun _ h => l.simple _ _ h (w727006.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have w097175 := h₁.w049585 fun _ h => l.model _ _ h ((w727006.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((w233073.next h₀).at h₁ 0)
  have w085426 := h₁.w049585 fun _ h => k.w363672 _ _ h ((w727006.next h₀).at h₁ 0) ((w723876.next h₀).at h₁ 0)
    ((m768693.next h₀).at h₁ 0)
  exact h₂.w858901 0 fun _ h => p.w667054 k.dual k.ext (p.w973454 k.pole l.place p.comap) _ _ h
    (((w727006.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (w085426.at h₂ 0) (w097175.at h₂ 0)

theorem w039100 (k : w997902) (s : w175802) (p : w463533) {H : ℕ → ℕ} (h₁ : w767388 H) (w344057 : w855058 H^[99 ^ 0] w704523)
    (fr : w855058 H^[99 ^ 1] w140078) :
    w765875 (w126701 H) ∧ (w855058 H^[99 ^ 0] v879065.w363823 → w532780 (w126701 H)) := by
  have w727006 : ∀ i, v074912.v602443 H^[99 ^ i] := fun i => (w344057.at h₁ i (Nat.zero_le i)).w505422.1
  have ce := h₁.w858901 0 fun _ h => k.w810432 _ _ h
  have w326395 := h₁.w858901 0 fun _ h => k.transfer _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.1
  have hs := h₁.w858901 0 fun _ h =>
    k.sections _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.2.1 (w344057.at h₁ 0).w616154
  have gp := h₁.w858901 0 fun _ h => s.genericPoint _ _ h (w727006 0)
  have pt := h₁.w858901 1 fun _ h => s.w629916 s.w683356 _ _ h (w727006 1) (w326395.at h₁ 1)
  have w665339 := h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).2 (w344057.at h₁ 1).w722752
  have pa := h₁.w858901 2 fun _ h => p.w263741 s.w683356 _ _ h (w727006 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have w026888 := h₁.w858901 2 fun _ h => s.w132855 s.w683356 _ _ h (w727006 2) (pt.at h₁ 2)
  have hb := h₁.w858901 2 fun _ h => s.w227848 s.w683356 _ _ h (w727006 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have w910061 := h₁.w858901 2 fun _ h => s.w766943 s.w683356 s.centre _ _ h (w727006 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.w395759 s.w683356 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.w326802 s.w766003 (s.w248950 s.w718459) k.wedge)
    (p.w055822 p.w995619 s.rank k.evaluation p.base) _ _ (h₁.w059522 3 (h₁.w111181 (by norm_num)))
    (w727006 3) (gp.at h₁ 3) (w910061.at h₁ 3) (pa.at h₁ 3) (w026888.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (w665339.at h₁ 3), fun w771921 => top.1 ?_⟩
  exact (h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).1 (w771921.at h₁ 1)).at h₁ 3

theorem w034730 (k : w997902) (k' : w329409.w997902) (l : w329409.w836271) (s : w175802) (p : w463533) (w : w211980)
    (e : w313652) : w451509 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, w767388 G → w855058 G P → w855058 (w126701 (w126701 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.w464388 b).trans (h₀.w126701.w464388 b)).trans (h' b)
  have a := w039100 k s p w.1.w126701.w126701 (up w.1 w.2.2) (w955460 k' l p w.1 fun _ h => (w.2.2 _ h).w505422.1)
  have b := w039100 k s p e.1.w126701.w126701 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (w955460 k' l p e.1 fun _ h => (e.2.2 _ h).weak.w505422.1)
  unfold w451509 w704379 w958404
  rw [three, three]
  exact ⟨⟨k.w617252 _ (k.w617252 _ (k.w617252 _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).w722752)⟩,
    k.w617252 _ (k.w617252 _ (k.w617252 _ w.2.1)), a.1⟩

theorem w014230 (k : w997902) (s : w175802) (p : w463533) (h₀ : v875870.w451509) (h : w451509) :
    w856990 ∧ w893283 ∧ w458635 := by
  have atlas := s.atlas k.w151690 s.w817967 s.w718459 (s.w248950 s.w718459)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.w377140 s.w683356
  have of := p.w141189 s.w683356 atlas
    (s.w379950 (s.w867677 s.w925912 s.w763979) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.w122657 s.w683356 poly s.w316021) s.w320193 p.generators
    (p.w122657 s.w683356 poly s.w316021) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.w140197 s.w683356 s.w817967 ((of _).1 h.1.2)⟩

end w439130.v875870.w604267
