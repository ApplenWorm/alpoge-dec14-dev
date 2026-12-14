module

public import P.M50779
import P.M86432
import P.M21700

@[expose] public section

open scoped ENNReal

noncomputable section

namespace w357961.w927660
open w919496

variable {A : v746865} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev w903618 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.w199037 ℓ U) ((A.pl ℓ).T.w247121 φ (A.w199037 ℓ U'))).toReal

private theorem v451400 (U : A.M.Sub ι) : (A.pl ℓ).T.v229830 (A.w199037 ℓ U) := (A.w087250 ℓ U).1

private theorem w511451 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.w199037 ℓ U) ((A.pl ℓ).T.w247121 φ (A.w199037 ℓ U')) ≠ ∞ :=
  w479343 (v451400 ℓ U).2.1 hφ _

private theorem w706898 (d : v622112 A) (h : A.v968609 U) (h' : A.v968609 U') :
    (A.pl ℓ).T.rel (A.w199037 ℓ (U ⊔ U')) (A.w199037 ℓ U ⊔ A.w199037 ℓ U') ≠ ∞ := by
  classical
  rw [← v746865.w308687]
  exact v746865.w892656 ℓ (d.summable _ _ (v746865.w999643 h h'))

theorem w249673 (d : v622112 A) (h : A.v968609 U) (h' : A.v968609 U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.w640768 ℓ U U' := by
  classical
  simp only [v746865.w241798]
  exact v746865.w337974 (d.summable _ _ (v746865.w999643 h h'))

theorem w904228 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : w903618 ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (w322504.w306537 U U'))
    ((A.w546284 ℓ).w980270 U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, w322504.w377411] at le

theorem w293169 (hφ : 0 ≤ φ) (U U' w070701 : A.M.Sub ι) :
    w903618 ℓ φ U w070701 ≤ w903618 ℓ φ U U' + w903618 ℓ φ U' w070701 :=
  ENNReal.toReal_le_add (w713315 φ _ _ _) (w511451 ℓ hφ U U') (w511451 ℓ hφ U' w070701)

private theorem w315436 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem w102578 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') (V : A.M.Sub ι) :
    w903618 ℓ φ (U ⊔ U') V ≤ w903618 ℓ φ U V + w903618 ℓ φ U' V + A.w640768 ℓ U U' :=
  w315436 (w859709 _ _ _ _) (w511451 ℓ hφ U V) (w511451 ℓ hφ U' V) (w706898 ℓ d h h')

theorem w003474 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') (V : A.M.Sub ι) :
    w903618 ℓ φ V (U ⊓ U') ≤ w903618 ℓ φ V U + w903618 ℓ φ V U' + A.w640768 ℓ U U' := by
  refine w315436 ?_ (w511451 ℓ hφ V U) (w511451 ℓ hφ V U') (w706898 ℓ d h h')
  rw [v746865.w569206]
  refine w216698 (v451400 ℓ U) (v451400 ℓ U') (v451400 ℓ _) ?_ hφ _
  simp only [← v746865.w569206, (A.w087250 ℓ _).2, w322504.w863387]

theorem w534037 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') :
    φ * rel U U' ≤ w903618 ℓ φ U U' + A.w640768 ℓ U U' := by
  have le := ENNReal.toReal_le_add (w449810 (v451400 ℓ U') (v451400 ℓ (U ⊔ U')) ((A.w199037 ℓ).mono le_sup_right) hφ _)
    (w511451 ℓ hφ U U') (w706898 ℓ d h h')
  rwa [(A.w087250 ℓ _).2, (A.w087250 ℓ _).2, ← w322504.w230914, ← w322504.w230914, ← w759258,
    ENNReal.toReal_ofReal (mul_nonneg hφ (w858848 U U'))] at le

end w357961.w927660
