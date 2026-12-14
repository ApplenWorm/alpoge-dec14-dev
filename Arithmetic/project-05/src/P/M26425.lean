module
public import P.M44123
public import P.M82565
public import P.M24050

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module w596018

section

attribute [-instance] w596018.v398430

def w047032 : Prop := w316916 → w351061.w162257

def w552871 : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(w256029, w702092 b) ≃+* Polynomial ℚ,
    ∀ (x : w256029) (hx : x ∈ w702092 b),
      algebraMap _ w256029.functionField
          (w256029.presheaf.germ (w702092 b) x hx (e.symm Polynomial.X)) =
        w793116 (b + 1) / w793116 b

def w122302 : Prop :=
  ∀ y : w256029, IsRegularLocalRing (w256029.presheaf.stalk y)

def w065345 : Prop := w552871 → w122302

def w787472 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(w256029, w702092 b),
    (w337898 b).2.fromSpec ⁻¹' (w992668 : Set w256029) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : w256029) (hx : x ∈ w702092 b),
        algebraMap _ w256029.functionField
            (w256029.presheaf.germ (w702092 b) x hx h) =
          w673851 b

def w913746 : Prop := w552871 → w787472

def w396210 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(w256029, w702092 b),
    w380778.ideal (w337898 b) = Ideal.span {h} ∧
      ∀ (x : w256029) (hx : x ∈ w702092 b),
        algebraMap _ w256029.functionField
            (w256029.presheaf.germ (w702092 b) x hx h) =
          w673851 b

def w022467 : Prop := w787472 → w396210

def w045310 : Prop :=
  ∀ y : w256029, ∃ (U : w256029.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(w256029, U.1)) (J : Finset (Fin n)),
    w013894 (w256029.presheaf.stalk y) n
        (fun i => w256029.presheaf.germ U.1 y hy (f i)) ∧
      w380778.ideal U = Ideal.span {∏ i ∈ J, f i}

def w971443 : Prop :=
  w552871 → w396210 → w045310

def w456917 : Prop :=
  w396210 →
    ∀ i, w481650.w670745 w380778 0 (w463685 i)

def w117801 : Prop :=
  w481650.w936987 w380778 w356589

def w423836 : Prop :=
  w396210 → w117801

def w612364 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    w481650.w371612 w380778 ![1, x] ≤ w351061.w647290 x

def w634500 : Prop := w117801 → w612364

def w922717 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : w481650.v294081 (IntermediateField.adjoin ℚ {x}))
      (s : w481650.X.presheaf.stalk P.pt),
      algebraMap _ w481650.K s = w144015 ∧
        P.iso ((w481650.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def w280301 : Prop := w552871 → w922717

def w682927 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : w481650.v294081 F)
    (s : w481650.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ w481650.K s = w144015 →
    P.iso ((w481650.X.residue P.pt).hom s) = x →
    w223183 P w481650.coord ![1, x] ∧ w223183 P w463685 ![1, x]

def w188915 : Prop :=
  w396210 →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : w481650.v294081 F)
      (s : w481650.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ w481650.K s = w144015 →
      P.iso ((w481650.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ w380778.support

def w650928 : Prop :=
  ∀ Z : TopologicalSpace.Closeds w481650.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : w481650.v294081 F)
        (s : w481650.X.presheaf.stalk P.pt),
        algebraMap _ w481650.K s = w144015 → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((w481650.X.residue P.pt).hom s)) f = 0

def w539711 : Prop := w552871 → w650928

def w512217 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def w671060 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    w351061.w647290 x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      w351061.w647290 (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end w439130.V.w052580
