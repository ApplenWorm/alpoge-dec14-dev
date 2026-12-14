import P.M53535
import P.M59996
import P.M62453
import P.M74468
import P.M59062
import P.M84519
import P.M52072
import P.M42768
import P.M66905
import P.M08817
import P.M19669
import P.M05400
import P.M99378
import P.M62239
import P.M90624
import P.M44814
import P.M24198
import P.M32862
import P.M11512

namespace w439130.w705092.Cone
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870 w439130.w534333 w374723

theorem w015931 {G₀ G : ℕ → ℕ} (t : v483322 G) (le : ∀ b, G₀ b ≤ G b) (frames : w291154 G₀ G₀) :
    w169651 (w126701 (w126701 (w126701 (w126701 G)))) := by
  have h₀ := t.good
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have h₃ := h₂.w126701
  have pl := w538559
  have fr : w855058 G^[99 ^ 0] fun H => w291154 H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (w056610.w637777.w211533 ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have w626589 := h₀.w858901 0 fun _ h => w140429 _ _ h
  have w744003 := h₀.w858901 0 fun _ h => Field.w946423 _ _ h (t.w727006.at h₀ 0)
  have w036286 := h₀.w858901 0 fun _ h =>
    w697949 t.w816557 _ _ h (t.w727006.at h₀ 0) (t.w340776.at h₀ 0) (t.w050415.at h₀ 0)
  have w156232 := h₀.w858901 1 fun _ h => Field.w144316 _ _ h (t.w727006.at h₀ 1) (w626589.at h₀ 1)
  have w326395 := h₀.w858901 1 fun _ h => v518328.w472349 _ _ h (t.w727006.at h₀ 1) (w744003.at h₀ 1)
  have w511031 := h₀.w858901 2 fun _ h => v879065.w937367 _ _ h (t.w727006.at h₀ 2) (w156232.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.w858901 2 fun _ h => w731884 pl _ _ h (t.w727006.at h₀ 2) (w326395.at h₀ 2)
  have fs := h₀.w858901 3 fun _ h => (w956547 pl _ _ h (t.w727006.at h₀ 3) (t.w810432.at h₀ 3)).1 (w511031.at h₀ 3)
  have sh := h₀.w858901 3 fun _ h => w765085 _ _ h (t.w727006.at h₀ 3) (t.w810432.at h₀ 3) (pt.at h₀ 3)
  have w723876 := h₀.w858901 (P := fun H => w058635 H (· = 1)) 4 fun _ h =>
    w262446 _ _ h (t.w727006.at h₀ 4) (sh.at h₀ 4) (w036286.at h₀ 4)
  have l₁ := t.w727006.next h₀
  have c₁ := t.w810432.next h₀
  have w309973 := h₁.w858901 0 fun _ h => w604267.w103703 t.dual t.ext t.w973454 _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.w363672.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.w858901 1 fun _ h => w604267.w157101 pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (w309973.at h₁ 1)
  have w398963 := h₁.w049585 (P := fun H => w058635 H fun _ => True) fun _ h => w325572 pl _ _ h ((w723876.next h₀).at h₁ 0)
  have w425014 := h₂.w858901 0 fun _ h => w383350 pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (w398963.at h₂ 0)
  exact ⟨w777505 pl, v746865.w477828,
    v746865.w130888 v746865.w023846 v746865.w477828, w897473.w652370.w109836,
    ((pa.next h₁).next h₂).next h₃, (w425014.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem w627043 (e : w374723.w836271) (p : Cone.w836271) {G₀ G : ℕ → ℕ} (h₀ : w767388 G) (w797214 : ∀ b, G₀ b ≤ G b)
    (frames : w291154 G₀ G₀) : w855058 (w126701^[10] G) w992774 := by
  have t := w818269 (h₀.w812168 3) fun _ h => w673938 _ _ ⟨h₀, h⟩
  have le := fun b => ((w797214 b).trans (h₀.w375972 0 3 b)).trans ((h₀.w812168 3).w464388 b)
  have w401430 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [w401430]
  generalize w126701 (w126701^[3] G) = H at t le
  have h₄ := t.good
  exact w008177 t p h₄.w126701.w126701.w126701.w126701 (fun b => (((h₄.w464388 b).trans (h₄.w126701.w464388 b)).trans
    (h₄.w126701.w126701.w464388 b)).trans (h₄.w126701.w126701.w126701.w464388 b)) (w015931 t le frames) (w034197 t e p)

end w439130.w705092.Cone
