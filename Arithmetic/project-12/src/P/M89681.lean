module
public import P.M16620

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private lemma w923762 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (h : C ≤ C')
    (H : w958199 F f ε C) : w958199 F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)

private lemma w201750 {F : Type} [Field F] [NumberField F] {δ K : ℝ} (hδ : 0 < δ)
    (H : ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * w647290 y + K) : w643302 F δ (K / (1 + δ)) := by
  intro y hy0 hy1
  have h1 : (1 + δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1

private lemma w441119 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma w991041 (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

def w949699 (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

def w647893 (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def w830267 (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ := K (D e H n) + C e H n

theorem w600890 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hM : w385720 D C)
    (hA : ∀ d m : ℕ, w588642 d (1 / ((m : ℝ) + 1)) (A d m)) : w295008 (w949699 D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  have hδ : 0 < δ := w991041 m
  set L := log |(discr F : ℝ)|
  have hL : 0 ≤ L := w441119 F
  have habc : w643302 F δ ((A d m : ℝ) * (1 + L) / (1 + δ)) := w201750 hδ (hA d m F hd)
  refine w923762 ?_ (hM f hf H n hH F _ habc)
  have h1 : (A d m : ℝ) * (1 + L) / (1 + δ) ≤ (A d m : ℝ) * (1 + L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : (C f.natDegree H n : ℝ) ≤ (C f.natDegree H n : ℝ) * (1 + L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [w949699, Nat.cast_add]
  nlinarith

theorem w576629 {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ} (hM : w385720 D C)
    (hC : ∀ d m : ℕ, w725609 d (1 / ((m : ℝ) + 1)) (C' d m)) : w300303 (w647893 D C C') := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  have hδ : 0 < δ := w991041 m
  set L := log |(discr F : ℝ)|
  have habc : w643302 F δ (L / d + (C' d m : ℝ) / (1 + δ)) := by
    intro y hy0 hy1
    have h1 : (1 + δ) ≠ 0 := by positivity
    have := hC d m F hd y hy0 hy1
    rw [← add_assoc, mul_add (1 + δ) _ ((C' d m : ℝ) / (1 + δ)), mul_div_cancel₀ _ h1]
    linarith
  refine w923762 ?_ (hM f hf H n hH F _ habc)
  have h1 : (C' d m : ℝ) / (1 + δ) ≤ (C' d m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [w647893, Nat.cast_add]
  linarith

theorem w888798 {D C : ℕ → ℕ → ℕ → ℕ} (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ}
    (hM : w385720 D C) (hK : w000510 F K) : w114378 F (w830267 D C K) := by
  intro f hf H n hH
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  have hδ : 0 < δ := w991041 m
  have habc : w643302 F δ ((K m : ℝ) / (1 + δ)) := w201750 hδ (hK m)
  refine w923762 ?_ (hM f hf H n hH F _ habc)
  have h1 : (K m : ℝ) / (1 + δ) ≤ (K m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [w830267, Nat.cast_add]
  linarith

private lemma w095289 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ) := by
  have h3 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  exact Computable.fst.pair (h2.pair h3)

theorem w531928 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => w949699 D C A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD w095289
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC w095289
  have hA' : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hA.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hA' hC''

theorem w245843 {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hC' : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => w647893 D C C' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD w095289
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC w095289
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => C' p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hC'.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hS hC''

theorem w370405 {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => w830267 D C K p.1 p.2.1 p.2.2 := by
  exact (Primrec.nat_add.to_comp).comp (hK.comp hD) hC

end w387988
