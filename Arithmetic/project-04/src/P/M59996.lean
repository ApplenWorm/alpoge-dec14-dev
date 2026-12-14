import P.M12494
import P.M10341
import P.M39644
import P.M82928
import P.M73624
import P.M76235
import P.M16210
import P.M09392
import P.M37839
import P.M92332
import P.M74520
import P.M96604
import P.M79550
import P.M60172
import P.M09560
import P.M92582
import P.M93650
import P.M27166
import P.M06075
import P.M97680
import P.M89505
import P.M16693
import P.M92092
import P.M73233
import P.M85917
import P.M76870
import P.M95899
import P.M30608
import P.M29202
import P.M30267
import P.M67177
import P.M54200
import P.M08486
import P.M84548
import P.M82876
import P.M94691

namespace w439130.w705092.w374723
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.w534333

theorem w818269 {G : ℕ → ℕ} (h₀ : w767388 G) (w727006 : w855058 G^[99 ^ 0] v074912.v602443) : v483322 (w126701 G) := by
  have h₁ := h₀.w126701
  have l := w329409.w652370
  have lb := w874697 (v651840.w873343 v651840.w925191 v651840.w810044 v651840.w865944)
    v651840.w165058
  have un := w408212 w820585 w356591 w189198 lb w387758
  have w951349 := l.pole (l.finite w850248.w850077 l.place)
  have ce := h₀.w858901 0 fun _ h => v518328.w919655 _ _ h
  have w723876 := h₀.w858901 0 fun _ h => v518328.w575562 _ _ h (w727006.at h₀ 0)
  have m768693 := h₀.w858901 0 fun _ h => v518328.w024286 _ _ h (w727006.at h₀ 0)
  have fa := h₀.w858901 1 fun _ h => v518328.w295778 _ _ h (w727006.at h₀ 1) (w723876.at h₀ 1)
  have al := h₀.w858901 1 fun _ h => l.w363672 w951349 _ _ h (w727006.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have w233073 := h₀.w858901 2 fun _ h => l.simple _ _ h (w727006.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have w097175 := h₀.w858901 0 fun _ h => Field.w686574 _ _ h (w727006.at h₀ 0)
  have re := h₀.w858901 0 fun _ h => w590617 w820585 _ _ h (w727006.at h₀ 0)
  have ge := h₀.w858901 1 fun _ h =>
    w662403 w820585 w850248.w130639 _ _ h (w727006.at h₀ 1) (w097175.at h₀ 1)
  have w537118 := h₀.w858901 2 fun _ h => w666656 w820585 w601677 w356591 w189198
    w703011 w777182 un w910235 _ _ h (w727006.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.w858901 3 fun _ h =>
    w172954 w601677 w518908 _ _ h (w727006.at h₀ 3) (re.at h₀ 3) (w537118.at h₀ 3)
  exact ⟨h₁, w850248.w850077, w850248.w207820, w850248.w122785,
    v875870.w604267.w374905 w850248.w850077 l.place v875870.w604267.w231144,
    w777182, lb, w518908, w601677, w387758, Field.w013826,
    Field.w615318, w874488.w184405, w727006.next h₀, ce.next h₀,
    h₀.w049585 fun _ h => v074912.w138827 _ _ h (w727006.at h₀ 0).1 (w727006.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.w049585 fun _ h => v518328.w414279 v651840.w925191 v651840.w810044 v651840.w865944 _ _ h
      ((w727006.next h₀).at h₁ 0) ((w723876.next h₀).at h₁ 0) ((m768693.next h₀).at h₁ 0),
    h₁.w049585 fun _ h => l.model _ _ h ((w727006.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((w233073.next h₀).at h₁ 0)⟩

theorem w850483 (p : w374723.w836271) (s : w175802) (w903181 : v746865.w920195) (w161648 : w897473.w859600)
    (lower : w897473.w259223) (w382262 : w079098) {G₀ G : ℕ → ℕ} (h₀ : w767388 G) (w797214 : ∀ b, G₀ b ≤ G b) :
    (w534333.w622430 G₀ → w855058 (w126701^[11] G) (v534810 w673823)) ∧
      (w014328 G₀ → w855058 (w126701^[11] G) (v534810 fun d _ => w443868 d)) := by
  have t := w818269 (h₀.w812168 3) fun _ h => w673938 _ _ ⟨h₀, h⟩
  have le := fun b => ((w797214 b).trans (h₀.w375972 0 3 b)).trans ((h₀.w812168 3).w464388 b)
  have w310868 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [w310868]
  generalize w126701 (w126701^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.w126701.w126701.w126701.w126701
  have up := fun b => (((h₄.w464388 b).trans (h₄.w126701.w464388 b)).trans (h₄.w126701.w126701.w464388 b)).trans
    (h₄.w126701.w126701.w126701.w464388 b)
  have w613781 := w592152 t p w903181 h₈ (fun b => (le b).trans (up b)) up (w139528 t p w382262)
  exact ⟨fun v => w948289 s w161648 lower h₈.w126701.w126701 (w613781.1 v),
    fun v _ h => w613781.2 v _ fun b => (h₈.w126701.w126701.w111181 (by norm_num) b).trans (h b)⟩

end w439130.w705092.w374723
