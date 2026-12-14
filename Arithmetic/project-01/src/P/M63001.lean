module
public import P.M18511
public import P.M46425

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain MvPolynomial

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma w719669 (hF : w185952) (m m' : w219925 L K g)
    (w789555 : m.w379608 m') : m.w229363 = m'.w229363 := by
  funext w
  unfold w219925.w229363 w219925.w588572
  simp only [hF g L K m m' w789555]

private lemma w107563 (hF : w185952) (m m' : w219925 L K g)
    (w789555 : m.w379608 m') (w075085 : ∀ s, m.w484065 s = m'.w484065 s) :
    m.w309385 = m'.w309385 := by
  unfold w309385 w219925.w548492
  simp only [w719669 hF m m' w789555, w075085]

omit [NumberField L] in
private lemma w653265 (hS : w815007) (m : w219925 L K g) (c : L) (hc : c ≠ 0)
    (hm : m.v703907) : (m.smul c hc).v703907 := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have w890153 : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using w890153
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end w219925

theorem w911779 : w705227 := by
  intro w876472 w695771 w522713 w946861 w098618 w672891 w860386 w701244 g
  obtain ⟨M₁, hM₁, hA⟩ := w876472 g
  obtain ⟨M₂, hM₂, hB⟩ := w695771 g
  obtain ⟨M₃, w188905, hC⟩ := w522713 g
  obtain ⟨M₄, w117832, hD⟩ := w098618 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have w451989 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, w960052⟩ := hA M hM d₁ τ hτ L i y hy hζ w799057 F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ w799057 F ρ hρ m' hm'
  have w713276 := hC M hM d₃ τ hτ L i y hy hζ w799057 F ρ hρ m' hm'
  have w107972 : ∀ w, m'.w229363 w ≠ ⊤ ∧ m'.w229363 w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), w713276 w⟩
  have hp : (m'.smul a ha).v703907 := w219925.w653265 w701244 m' a ha hm'
  have w789555 : m.w379608 (m'.smul a ha) := by
    change m.v489398 = (m'.smul a ha).v489398
    rw [w672891, w960052]
  have w075085 : ∀ s, m.w484065 s = (m'.smul a ha).w484065 s :=
    hD M hM w451989 τ hτ L i y hy hζ w799057 F ρ hρ m (m'.smul a ha) hp w789555
  rw [w219925.w107563 w860386 m (m'.smul a ha) w789555 w075085,
    w219925.w667761 w946861 m' a ha hfin w107972 hm']

end w439130.w611278
