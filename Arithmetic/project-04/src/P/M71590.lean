import P.M39371
import P.M12494

namespace w439130.w705092.Cone
open w439130.V w439130.V.w618655 w439130.V.w214750 w374723

def w182204 : Prop := w654715 → w850248.w248227 → w850248.w469660 → v875870.w604267.w651519 →
  ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → v518328.w281902 G → w329409.w363371 G → w606356 G'
def w050779 : Prop := w654715 → w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G →
  v875870.w604267.w676429 G → w534333.w572940 G → w438819 G'
def w175547 : Prop := ∀ G, v875870.w805800 G → w641364 G

structure w836271 : Prop where
  present : w654715
  maps : w266849
  divisors : w680806
  power : w891773
  w483221 : w214403
  clear : w317058
  subfield : w963404
  space : w792010
  w948810 : w309955
  round : w271290
  w319470 : w287199
  step : w046173
  steps : w919662
  small : w947287
  w617739 : w337978
  w290733 : w599392
  w495891 : w970938
  frames : w164103
  w524489 : w662846
  w809793 : w514632
  laurent : v674092
  scale : w110070
  cone : w154407
  slice : w383278
  restrict : v476997
  w925191 : w081035
  w319290 : w801895
  values : w644813
  w045661 : w586658
  w641508 : w289137
  integral : w796395
  w232021 : w135956
  w473795 : w245509
  score : w525346
  w342749 : w989642
  w805965 : w158839
  w507786 : w308718
  w717648 : w758628
  free : w075858
  field : w839621
  solutions : w282919
  w382262 : w489669
  model : w029952
  root : w795334
  w480861 : w231483
  choice : w216165
  w451699 : w502539
  height : w691210
  w667054 : w182204
  w041870 : w050779
  w449595 : w175547

structure w169651 (G : ℕ → ℕ) : Prop where
  w683356 : w110534
  w903181 : v746865.w920195
  w023846 : v746865.w754696
  w109836 : w897473.w711672
  pair : w855058 G^[99 ^ 0] v875870.w604267.w676429
  regular : w855058 G^[99 ^ 0] w534333.w572940
  w449595 : w855058 G^[99 ^ 0] v875870.w805800

variable {G : ℕ → ℕ}

theorem w034197 (t : v483322 G) (e : w374723.w836271) (p : w836271) :
    w855058 (w126701 (w126701 (w126701 (w126701 G))))^[99 ^ 1] w113038 := by
  have h₀ := t.good
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have h₃ := h₂.w126701
  have h₄ := h₃.w126701
  have w845128 := p.maps t.dual t.ext
  have w845117 := p.divisors p.present (e.w504398 t.w269525 t.w205107 t.w816557)
    (e.w614217 t.w205107 t.dual t.ext)
  have ul := h₀.w858901 0 fun _ h => e.w210231 t.conductor _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have w603763 := h₀.w858901 0 fun _ h => e.w146028 t.pole _ _ h (t.w727006.at h₀ 0) (t.generator.at h₀ 0)
  have w144888 := h₀.w858901 0 fun _ h => e.cut _ _ h (t.w727006.at h₀ 0)
  have cl := h₀.w858901 0 fun _ h => p.clear _ _ h
  have w517334 := h₀.w858901 1 fun _ h => p.w483221 p.present _ _ h (ul.at h₀ 1) (w603763.at h₀ 1)
    (e.w229215 t.pole _ (t.w464224.at h₀ 1)) (w144888.at h₀ 1)
  have sp := h₀.w858901 2 fun _ h => p.space t.pole w845128 w845117 _ _ h (t.w727006.at h₀ 2) (w517334.at h₀ 2) (cl.at h₀ 2)
  have w723876 := h₀.w858901 0 fun _ h => p.round t.w816557 (e.w585214 t.w574986) _ _ h (t.w727006.at h₀ 0)
    (t.w340776.at h₀ 0) (t.w050415.at h₀ 0)
  have l₁ := t.w727006.next h₀
  have fr := h₁.w858901 0 fun _ h => p.w667054 p.present t.dual t.ext t.w973454 _ _ h (l₁.at h₁ 0)
    ((t.w810432.next h₀).at h₁ 0) (t.w363672.at h₁ 0) (t.model.at h₁ 0)
  have w222901 := h₁.w858901 1 fun _ h => p.w948810 _ _ h (l₁.at h₁ 1) ((t.w810432.next h₀).at h₁ 1)
    ((w517334.next h₀).at h₁ 1) (fr.at h₁ 1)
  have w398963 := h₁.w049585 fun _ h => p.w319470 _ _ h ((w723876.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.w858901 0 fun _ h => p.step w845128 _ _ h (l₂.at h₂ 0) (((w517334.next h₀).next h₁).at h₂ 0)
    ((w222901.next h₁).at h₂ 0) (w398963.at h₂ 0)
  have al := h₃.w049585 fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.w858901 0 fun _ h => p.small w845128 (p.power w845117) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem w008177 (t : v483322 G) (p : w836271) {H : ℕ → ℕ} (h₀ : w767388 H) (le : ∀ b, G b ≤ H b)
    (q : w169651 H) (small : w855058 H^[99 ^ 1] w113038) : w855058 (w126701 (w126701 H)) w992774 := by
  have up : ∀ {P}, w855058 G^[99 ^ 0] P → w855058 H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.w727006
  have ce := up t.w810432
  have ge := up t.generator
  have w845128 := p.maps t.dual t.ext
  have sr := p.w925191 p.restrict
  have sl := p.slice w845128 (p.w617739 t.dual t.ext) p.w290733 (p.w524489 w845128 (p.frames t.w205107 t.dual p.w495891))
    p.w809793 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.w858901 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.w858901 0 fun _ h => p.clear _ _ h
  have w592866 := h₀.w858901 0 fun _ h => p.subfield w845128 _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have w415444 := h₀.w858901 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have w723876 := h₀.w858901 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have w613781 := h₀.w858901 1 fun _ h => p.w045661 q.w683356 _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.w858901 1 fun _ h => p.w641508 t.w816557 _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have w465623 := h₀.w858901 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.w858901 1 fun _ h => p.w041870 p.present q.w683356 _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have w379032 := h₀.w858901 1 fun _ h => p.field t.dual t.ext p.w717648 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have w590779 := h₀.w858901 1 fun _ h => p.w382262 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (w415444.at h₀ 1)
  have w302158 := h₀.w858901 1 fun _ h => p.w480861 w845128 p.scale sl _ _ h (la.at h₀ 1) (w592866.at h₀ 1) (w723876.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.w858901 1 fun _ h => p.choice w845128 _ _ h (la.at h₀ 1) (va.at h₀ 1) (w723876.at h₀ 1)
  have w097175 := h₀.w858901 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (w379032.at h₀ 2) (w590779.at h₀ 2)
  have sf := h₀.w858901 2 fun _ h => p.w232021 w845128 p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.w858901 2 fun _ h => p.score q.w683356 p.present _ _ h (va.at h₀ 2) (w613781.at h₀ 2)
    (p.w449595 _ (q.w449595.at h₀ 2))
  have gp := h₀.w858901 3 fun _ h => p.w473795 q.w683356 _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (w465623.at h₀ 3)
    (sf.at h₀ 3)
  have w170323 := h₀.w858901 4 fun _ h => p.w342749 q.w683356 w845128 (p.w319290 q.w903181 q.w023846 q.w109836 p.restrict) _ _ h
    (w613781.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have w005041 := h₀.w858901 5 fun _ h => p.w451699 q.w683356 q.w903181 _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (w302158.at h₀ 5) (ch.at h₀ 5) (w170323.at h₀ 5)
  intro G' h
  refine p.height q.w903181 (p.w805965 q.w903181 p.scale p.restrict sr) (p.w507786 q.w683356 q.w903181 p.scale p.restrict)
    _ _ h₀.w126701 (fun g N F _ _ y hN => ?_) (w097175 _ (h₀.w111181 (by norm_num))) (w005041 _ (h₀.w111181 (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.w126701 g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end w439130.w705092.Cone
