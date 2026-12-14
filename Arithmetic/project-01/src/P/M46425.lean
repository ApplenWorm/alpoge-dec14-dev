module
public import P.M05176
public import P.M36704
public import P.M48884
public import P.M68239
public import P.M45043
public import P.M22862
public import P.M12947
public import P.M18769
public import P.M28461
public import P.M29730
public import P.M86545
public import P.M13918
public import P.M39149
public import P.M08770
public import P.M84338
public import P.M85321

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain MvPolynomial

theorem w101735 : w101391 :=
  w586192 w570532

theorem w511757 : w539907 :=
  w081959

theorem w966955 : w122312 :=
  w831660

theorem w616905 {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
      w099430 L i τ M F ρ :=
  w863189 w101735 M L i τ hτ

theorem w745780 : w389665 :=
  w207830 w292081

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem w667761 (hs : w433135) (m : w219925 L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.w229363).Finite)
    (w107972 : ∀ w, m.w229363 w ≠ ⊤ ∧ m.w229363 w ≠ ⊥) (hreg : m.v703907) :
    (m.smul c hc).w309385 = m.w309385 :=
  w748121 w955625 w424649
    w399638 w338642 hs m c hc hfin w107972 hreg

theorem w438380 (hc : w079208) (m m' : w219925 L K g)
    (w789555 : m.w379608 m') : m.w309385 = m'.w309385 :=
  w926476 w753934 w249971
    (w539959 w168090) hc m m' w789555

end w219925

theorem w618710 (hR : w962904) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
        w046480 i (w667951 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
          w099430 L i τ M F ρ ∧ ∃ m : w219925 L (w508860 hM ρ) g, m.v703907 :=
  w084990 w101735 hR g

end w439130.w611278
