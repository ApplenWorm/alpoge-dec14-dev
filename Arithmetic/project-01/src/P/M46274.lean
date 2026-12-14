module
public import P.M19553
public import P.M83496
public import P.M10795

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

theorem w514898 {c : ℕ → ℝ} (h : w312704 c) :
    w614485 := fun g => ⟨c g, h g⟩

theorem w330281 {c : ℕ → ℝ} (h : w486979 c) : w676422 :=
  fun g => ⟨c g, h g⟩

theorem w509479 {M₁ : ℕ → ℝ → ℕ}
    (h : w952278 M₁) : w627609 :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem w211940 {L : ℕ → ℕ} (h : w958583 L) :
    w277443 := fun g => ⟨L g, h g⟩

theorem w873516 {M₁ : ℕ → ℝ → ℕ} (h : w813510 M₁) :
    w796858 := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem w513212 {L : ℕ → ℕ} (h : w224569 L) :
    w859163 := fun g => ⟨L g, h g⟩

theorem w881724 {L : ℕ → ℕ} (h : w490670 L) : w315798 :=
  fun g => ⟨L g, h g⟩

theorem w405023 {L : ℕ → ℕ} (h : w626260 L) :
    w280934 := fun g => ⟨L g, h g⟩

theorem w401592 {L : ℕ → ℕ} (h : w076006 L) :
    w437295 := fun g => ⟨L g, h g⟩

theorem w386137 {L : ℕ → ℕ} (h : w402324 L) :
    w738488 := fun g => ⟨L g, h g⟩

theorem w606406 {K : ℕ → ℝ → ℝ} (h : w256247 K) :
    w459314 := fun g c hc => ⟨K g c, h g c hc⟩

theorem w995682 {N₀ : ℕ → ℝ → ℕ} (h : w676360 N₀) :
    w955950 := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem w294786 {N₀ : ℕ → ℕ} (h : w269228 N₀) :
    w475690 := fun g => ⟨N₀ g, h g⟩

def w234762 (g : ℕ) : ℝ :=
  min (w620392 w269652 g) (1 / 2)

def w533921 (g : ℕ) : ℕ :=
  2 * max (w249641 g (w234762 g)) 1

def w052840 (g : ℕ) : ℕ :=
  2 * max (w119285 g (w234762 g)) 1

def w546902 (g : ℕ) : ℕ :=
  w533921 g * w052840 g

def w317471 (g : ℕ) : ℕ :=
  max (⌈2 * w811298 g (w234762 g)⌉₊ + 1) 1

theorem w160267 (hH : w204720) (hM : w388006)
    (hS : w305356) : w486979 w234762 :=
  hS _ w998996 (hM _ hH) w484844

theorem w582304 (hH : w204720)
    (hM : w388006) (hS : w305356)
    (hR : w537781) (hF : w869609) :
    w958583 w533921 :=
  hF w234762 w249641 w998996
    (w160267 hH hM hS) hR
    (w806382 w998996
      (w843420 w998996 w282400
        w847109 w982218) w677155)

theorem w975628 (hH : w204720)
    (hM : w388006) (hS : w305356) (hD : w150324)
    (hC : w028953) : w224569 w052840 :=
  hC w234762 w119285 w998996 (w160267 hH hM hS)
    (w843420 w998996 w282400
      w847109 w982218) w677155 hD

theorem w311871 (w416322 : w597083) (hH : w204720)
    (hM : w388006) (hS : w305356)
    (hR : w537781) (hF : w869609)
    (hD : w150324) (hC : w028953) (hI : w539849) :
    w490670 w546902 :=
  hI _ _ (w198763 w677155) w416322
    (w582304 hH hM hS hR hF) w677155
    (w975628 hH hM hS hD hC) w300926
    w766040
    (w260579 w124467 w064038)
    w168237

theorem w914147 (hH : w204720) (hM : w388006)
    (hS : w305356) (hK : w570815)
    (hP : w177486) (hT : w480240) :
    w269228 w317471 :=
  hT w234762 _ w998996 (w160267 hH hM hS)
    (hP _ w282400 w847109 w417382 hK)
    w004208

end w439130.w611278.w960567
