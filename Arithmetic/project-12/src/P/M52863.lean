module
public import P.M36445
public import P.M89681
public import P.M67170
public import P.M39883

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

theorem w110834 {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, w588642 d (1 / ((m : ℝ) + 1)) (A d m)) :
    w295008 (w949699 w365714 w602439 A) :=
  w600890 w745474 hA

theorem w726990 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => w949699 w365714 w602439 A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  w531928 w754392.to_comp w724805.to_comp hA

theorem w540361 {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, w725609 d (1 / ((m : ℝ) + 1)) (C' d m)) :
    w300303 (w647893 w365714 w602439 C') :=
  w576629 w745474 hC

theorem w065144 {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      w647893 w365714 w602439 C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  w245843 w754392.to_comp w724805.to_comp hC

theorem w249110 (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : w000510 F K) :
    w114378 F (w830267 w365714 w602439 K) :=
  w888798 F w745474 hK

theorem w950134 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => w830267 w365714 w602439 K p.1 p.2.1 p.2.2 :=
  w370405 w754392.to_comp w724805.to_comp hK

theorem w946035 {K : ℕ → ℕ} (hK : ∀ m : ℕ, w481361 (1 / ((m : ℝ) + 1)) (K m)) :
    w793295 (w452801 w365714 w602439 K) :=
  w447133 w745474 hK

theorem w511536 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => w452801 w365714 w602439 K p.1 p.2.1 p.2.2 :=
  w819305 w754392.to_comp w724805.to_comp hK

theorem w216506 {K : ℕ → ℕ} (hK : ∀ m : ℕ, w481361 (1 / ((m : ℝ) + 1)) (K m)) :
    w324264 (fun e H n => w452801 w365714 w602439 K e H n + 1) :=
  w054829 (w946035 hK)

theorem w404280 {K : ℕ → ℕ} (hK : ∀ m : ℕ, w481361 (1 / ((m : ℝ) + 1)) (K m)) :
    w437712 (w452801 w365714 w602439 K) :=
  w771799 (w946035 hK)

end w387988
