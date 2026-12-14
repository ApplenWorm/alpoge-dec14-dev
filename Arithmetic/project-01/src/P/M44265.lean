import P.M20782
import P.M91209

noncomputable section

open MvPolynomial Metric w439130 w439130.V.w052580 w439130.w772194

namespace w675311

def w740875 (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → w887255 n d a b I → w958147 I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → v795747.w193029 g e x O → w060234 n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ v795985 (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      w816067 k p m (fun i => w733592.v440608 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → v795747.w311490 g e x O (w733592.v440608 k m τ (f i))

def w866665 : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (v506607 p)) (Φ : v506607 p → A →ₐ[k] ℂ) (g : v506607 p → ℂ)
  (V : v506607 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → w109492 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (w984732 j) = ∑ i, V y j i * Φ y (δ i a)) →
    w668776 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, w171915 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure w182820 : Prop where
  w885508 : w566298 → w866665
  w279075 : w365929 → w878916 → w341306.w521420 → w866665 → w341306.w098372 → w341306.w049159 → w217964
  w885858 : w041309 → w069227 → v806492
  w170296 : w566127 → w198649 → w183922 → w735176 → w715468 → w709329 → w101886 → w341306.w799124 →
    ∀ a b, 0 < a → w023567 a b → w740875 a b

theorem w335914 {a b : ℕ} (ha : 0 < a) (hm : w023567 a b) (f : w341306.w682810) (y : w341306.w182820) (z : w341306.w403962)
    (w605533 : w069227) (w877789 : w341306.w776185.w048899) (l : w369124) (m : w682810) (t : w581016) (x : w182820) :
    (w523715 a b ∧ w321121 a b) ∧ w740875 a b :=
  have w510753 := y.reg z.evaluation f.w643805
  have ev := y.w130779 z.w364208 z.w126121 z.w956520 z.w724627 f.w643805
  have be := y.below z.w756031 z.w778920 (y.w129731 z.w579457)
  have w265582 : w341306.w403563 := ⟨y.w952221 z.compactness, y.w316949 z.w785602,
    y.w050123 z.w711123 w510753 y.w467865, y.w714957 z.w514618 f.w643805,
    y.w279075 z.w425308 z.w058465 ev (y.w885508 z.w446973) be y.w671104⟩
  have w169351 := x.w279075 z.w425308 z.w058465 ev (x.w885508 z.w446973) be y.w671104
  have w470490 := x.w885858 z.w956520 w605533
  have k := w545057 f l m
  have w488808 := k.tow696729
  have mm := t.w700928 w488808
  have cl := t.closure k.field
  have fl := t.w043282 k mm cl
  have st := t.w006465 k fl (t.w356663 k (t.sep w488808 t.w640657 mm (t.ratio w488808 t.w640657 (t.constant w488808))
    (t.w722955 w488808 t.w640657 t.derive (t.w354250 w488808) (t.w071105 t.w640657))) cl fl) (t.w132151 k.w547636)
    (t.w208618 k.w547636) (t.w740013 k.w547636)
  ⟨w847207 ha hm f w265582 w877789 w169351 w470490 l m t,
    x.w170296 k (m.w149801 k (m.w971237 k) (m.w532098 k)) fl (t.w798208 k st (t.w449896 k (m.w669462 k)))
      (t.w627781 k st) (w951237 f w470490 l m) (w516783 f w265582 w877789 w169351 l m) w510753 a b ha hm⟩

end w675311
