import P.M32913
import P.M37149
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
variable {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w694788 : ℕ → ℕ}

def w100282 : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w761581 (w135238 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem w379090 : Computable w494386 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    w040872 (w040872 (v100079 (w004186 4) Computable.id) Computable.id) (w947723 Computable.id (w004186 1))

theorem w249814
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w194220 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (hH : w065262 w939421) (hG : w968121) (hE : w768717)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (w062830 :
        w629605) (hn : w306568)
    (hs : w159629 Cₛ) (hp : w858582 w694788) : w563053 :=
  ⟨fun p => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 p.1 p.2.1 p.2.2.1 p.2.2.2, w494386,
    w552764 w063597 c₃ w425468 w114470 w194220 w505693 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    w379090, w898170 hH hG hE h1 h3 he hcb hdm hdu hw h7 w062830 hn hs hp⟩

theorem w855956
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w194220 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (hH : w065262 w939421) (hG : w968121) (hE : w768717)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (w062830 :
        w629605) (hn : w306568)
    (hs : w159629 Cₛ) (hp : w858582 w694788) (hF :
        w684879) : w263690 :=
  ⟨fun p => max (w543805 w939421 C₃ w075691 C₇ Cₛ w694788 p.1 p.2.1 p.2.2.1 p.2.2.2) (w494386 p.1),
    Primrec.nat_max.to_comp.comp
      (w552764 w063597 c₃ w425468 w114470 w194220 w505693 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (w379090.comp Computable.fst),
    w660306 hH hG hE h1 h3 he hcb hdm hdu hw h7 w062830 hn hs hp hF⟩

theorem w137453
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (hH : w065262 w939421) (hG : w968121) (hE : w329151)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (hp :
        w858582 w694788)
    (hsub : w926357) : w153412 :=
  ⟨fun p => w662709 w939421 C₃ w075691 C₇ w694788 p.1 p.2.1 p.2.2,
    w552764 (Cₛ := fun _ _ _ => 0) w063597 c₃ w425468 w114470 (Computable.const 0) w505693 Computable.fst
      (w947723 Computable.fst (w004186 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    w426400 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end w403962.w560503
