module
public import P.M84485
public import P.M24525
public import P.M14239
public import P.M54223
public import P.M64703
public import P.M80922
public import P.M90485
public import P.M20980

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type}

theorem w084521.w841495.v513519 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b) {V : w084521 hT s d Ω}
    (hV : V.w841495 b) (o : Ω) (η : s.w114624) {sc : w852238 s.σ.g → (V.X o).F}
    (w890153 : ∀ c, (w438057 (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : w130153 (w852238 s.σ.g) s.w252263 (V.X o).F}
    (ht : t.w487496 ((V.C o).v761929 η) fun c => sc c • (V.C o).w116414 (V.f o) η c) :
    t.w841495 (w438057 (V.X o).F (V.J o)) (w126701^[6] G b) := by
  have hH : w767388 (w126701^[5] G) := hG.w812168 5
  have hC : (V.C o).v452669 (V.J o) ((w126701^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact w936449.w841495.v607845 hG hs hd hV.w290048 o
  have h1 : b ≤ (w126701^[5] G)^[1] b := hH.v558824 1 le_rfl
  have h12 : (w126701^[5] G)^[1] b ≤ (w126701^[5] G)^[12] b := hH.w324033 (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).w788913 (V.J o) (s.w702092 η) ((w126701^[5] G)^[2] b)
      ((V.C o).w116414 (V.f o) η c) := fun c =>
    (w433795.v452669.w116414 hG (hs.mono h1) hC (s.w702092 η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.w970934 (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).w788913 (V.J o) (s.w702092 η) ((w126701^[5] G)^[12] b)
      (sc c • (V.C o).w116414 (V.f o) η c) :=
    fun c => (w698571.smul hH (hL c) (hH.v558824 2 (w890153 c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).v761929 η).v024771 (sc c • (V.C o).w116414 (V.f o) η c) := fun c =>
    (((V.C o).w214601 (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have w012405 := hC.mono h12
  have w447202 : s.w841495 ((w126701^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (w852238 s.σ.g) ≤ (w126701^[5] G)^[12] b :=
    hH.up (w611590 hH (i := 0) hs.model.w236986) (by norm_num)
  have hT : s.w252263 ≤ (w126701^[5] G)^[12] b := hH.up (w119141.w841495.w880978 hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.w219179 (k := 5) (n := 13) (by norm_num)
      (hG.w970934 (k := 2) (l := 5) (i := 12) (by norm_num)
        (w433795.v452669.w920124 hG w447202 w012405 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.w219179 (k := 5) (n := 13) (by norm_num)
      (hG.w970934 (k := 2) (l := 5) (i := 12) (by norm_num)
        (w433795.v452669.w244011 hG w012405 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end w439130.w250134
