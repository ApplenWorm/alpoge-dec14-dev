module
public import P.M84485
public import P.M24525
public import P.M54223
public import P.M33752
public import P.M76085
public import P.M81804

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) (J : ℝ)

abbrev w788913 (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := w698571 X.F J (C.w940468 c) (C.w225255 c) n w

structure v452669 (n : ℕ) : Prop where
  w399135 : ∀ c, (w438057 X.F J).w284285.size (C.G c) ≤ n
  poly : (w438057 X.F J).v185148.size C.π ≤ n
  value : ∀ a, (w438057 X.F J).size (C.a a) ≤ n
  w940468 : ∀ c c', C.w788913 J c n (C.w940468 c')
  w225255 : ∀ c c', C.w788913 J c n (C.w225255 c')
  ratio : ∀ c c' j, C.w788913 J c n (C.w975593 c c' j)

variable {C J}

theorem v452669.mono {m n : ℕ} (h : C.v452669 J m) (hm : m ≤ n) : C.v452669 J n :=
  ⟨fun c => (h.w399135 c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.w940468 c c').mono hm, fun c c' => (h.w225255 c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end w433795

theorem w936449.w841495.v607845 {G : ℕ → ℕ} (hG : w767388 G) {s : w119141} {d b : ℕ} {Ω : Type}
    (hs : s.w841495 b) (hd : d ≤ b) {V : w936449 s d Ω} (hV : V.w841495 b) (o : Ω) :
    (V.C o).v452669 (V.J o) (w126701^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.v558824 5 hs.model.w236986
  have hdb : d ≤ G^[5] b := hG.v558824 5 hd
  have hcb : w256659 s.σ.g ≤ G^[5] b := w887445 hG (i := 0) (hG.v558824 0 hs.model.w236986)
  have he := V.v634792 o
  have w513829 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ w126701^[5] G b := fun n hn hx =>
    hG.w775925 (k := 1) (hG.w033403 hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ w126701^[5] G b := fun hx => hG.w150563 5 hx
  have hE := fun c => (V.C o).w400542 c
  refine ⟨fun c => w513829 (5 + 30) (by norm_num) (w194980.w889952.w344551 hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (w194980.w889952.w758177 hG hg hgb hdb hcb he (hE c) hcb (V.w623496 c')).mono
      (w513829 (5 + 74) (by norm_num) le_rfl)
  · exact (w194980.w889952.w155161 hG hg hgb hdb hcb he (hE c) hcb (V.w623496 c')).mono
      (w513829 (5 + 74) (by norm_num) le_rfl)
  · exact (w194980.w889952.w420181 hG hg hgb hdb hcb he (hE c) hcb (V.w623496 c' j)
      (V.w623496 c 0)).mono (w513829 (5 + 74) (by norm_num) le_rfl)

end w439130.w250134
