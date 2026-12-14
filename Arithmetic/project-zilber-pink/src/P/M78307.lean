module
public import P.M50779
import P.M86432
import P.M21700

@[expose] public section

open scoped ENNReal

noncomputable section

namespace w357961.w927660
open w919496 v556251 v517067

variable {A : v746865} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev w903618 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.w199037 ℓ U) ((A.pl ℓ).T.w247121 φ (A.w199037 ℓ U'))).toReal

variable {ℓ} in
private theorem w511451 (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.w199037 ℓ U) ((A.pl ℓ).T.w247121 φ (A.w199037 ℓ U')) ≠ ∞ :=
  w479343 (A.w087250 ℓ U).1.2.1 hφ _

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
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * w322504.w553964 V := fun V => mul_nonneg hφ (w694147.w919790 V)
  have e := congrArg ENNReal.toReal
    (w231834 ((A.w199037 ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [w158477 (A.w087250 ℓ _).1 hφ, w407204 (A.w087250 ℓ _).1 hφ,
    (A.w087250 ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (w511451 (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : w903618 ℓ φ U U' ≤ w903618 ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (w511451 hφ)
    ((A.pl ℓ).T.w895721 _ (sup_le_sup_right ((A.w199037 ℓ).mono inf_le_right) _))
  show _ ≤ φ * (w322504.w553964 U - w322504.w553964 (U ⊓ U'))
  linarith

theorem w293169 (hφ : 0 ≤ φ) (U U' w070701 : A.M.Sub ι) :
    w903618 ℓ φ U w070701 ≤ w903618 ℓ φ U U' + w903618 ℓ φ U' w070701 :=
  ENNReal.toReal_le_add (w713315 φ _ _ _) (w511451 hφ) (w511451 hφ)

private theorem w315436 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem w102578 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') (V : A.M.Sub ι) :
    w903618 ℓ φ (U ⊔ U') V ≤ w903618 ℓ φ U V + w903618 ℓ φ U' V + A.w640768 ℓ U U' :=
  w315436 (w859709 _ _ _ _) (w511451 hφ) (w511451 hφ)
    (w706898 ℓ d h h')

theorem w003474 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') (V : A.M.Sub ι) :
    w903618 ℓ φ V (U ⊓ U') ≤ w903618 ℓ φ V U + w903618 ℓ φ V U' + A.w640768 ℓ U U' := by
  have key := w216698 (A.w087250 ℓ U).1 (A.w087250 ℓ U').1 (A.w087250 ℓ (U ⊔ U')).1
    (by simp only [← v746865.w569206, (A.w087250 ℓ _).2, w322504.w863387]) hφ (A.w199037 ℓ V)
  rw [← v746865.w569206] at key
  exact w315436 key (w511451 hφ) (w511451 hφ) (w706898 ℓ d h h')

theorem w534037 (d : v622112 A) (hφ : 0 ≤ φ) (h : A.v968609 U) (h' : A.v968609 U') :
    φ * rel U U' ≤ w903618 ℓ φ U U' + A.w640768 ℓ U U' := by
  have key := w449810 (A.w087250 ℓ U').1 (A.w087250 ℓ (U ⊔ U')).1 ((A.w199037 ℓ).mono le_sup_right)
    hφ (A.w199037 ℓ U)
  simp only [(A.w087250 ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨w511451 hφ, w706898 ℓ d h h'⟩)] at key
  show φ * (w322504.w553964 U - w322504.w553964 (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * w322504.w863387 U U')).trans
    (key.trans ENNReal.toReal_add_le)

end w357961.w927660
