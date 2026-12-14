import P.M99255
import P.M21322

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w133264
variable {A : v166225}

theorem w569206 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.w199037 ℓ (S ⊓ S') = A.B.w199037 ℓ S ⊓ A.B.w199037 ℓ S' := by
  have h1 : w837720 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, v747052.Sub.w814341] using A.B.w373948 ℓ 1 S S'

theorem w499614 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.w530411 S') =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (S ⊔ S')) (A.B.w199037 ℓ S ⊔ A.B.w199037 ℓ S') := by
  have : w837720 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [w837720]
  rw [w585747.w546686, this, A.B.w789482, v747052.Sub.w182493, v747052.Sub.w182493]
  simp only [v747052.Sub.v117787]

theorem w569339 {S S' : A.M.Sub Unit} (h : A.v968609 S) (h' : A.v968609 S') :
    w766327 fun ℓ => (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (S ⊔ S')) (A.B.w199037 ℓ S ⊔ A.B.w199037 ℓ S') := by
  simp only [← w499614]
  exact A.dg.summable _ _ (v747052.v968609.w530411 h h')

theorem w630721 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (w386586 S).index ℓ = 0 :=
  (A.v132842 ℓ).T.w644840 le_rfl

theorem w851878 {S : A.M.Sub Unit} (h : A.v968609 S) : (w386586 S).w767388 :=
  ⟨h, fun _ => le_rfl, w766327.v665726.mono fun ℓ => (w630721 S ℓ).le⟩

variable {a b : w882117 A}

theorem w542024 (ha : a.w767388) (hb : b.w767388) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (a.1 ⊔ b.1)) (A.B.w199037 ℓ a.1 ⊔ A.B.w199037 ℓ b.1) := by
  have hle : A.B.w199037 ℓ a.1 ⊔ A.B.w199037 ℓ b.1 ≤ A.B.w199037 ℓ (a.1 ⊔ b.1) := (A.B.w199037 ℓ).mono.le_map_sup _ _
  simp only [w882117.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [w569206, (A.v132842 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.v132842 ℓ).T.w680505 (ha.le ℓ) (hb.le ℓ), add_comm]

theorem w767388.v479243 (ha : a.w767388) (hb : b.w767388) : (a ⊔ b).w767388 where
  word := v747052.v968609.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.w199037 ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (w569339 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (w542024 ha hb ℓ).le

theorem w767388.v467638 (ha : a.w767388) (hb : b.w767388) : (a ⊓ b).w767388 where
  word := v747052.v968609.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (w569206 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (w569339 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (w542024 ha hb ℓ).le

theorem w133705 (ha : a.w767388) (hb : b.w767388) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.w640768 ℓ a.1 b.1 := by
  have hs := w569339 ha.word hb.word
  have hsup := w767388.v479243 ha hb
  have hinf := w767388.v467638 ha hb
  rw [← (hsup.fin.v261534 hw).tsum_add (hinf.fin.v261534 hw),
    ← (ha.fin.v261534 hw).tsum_add (hb.fin.v261534 hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.v261534 hw).add (hb.fin.v261534 hw)).tsum_add (hs.v261534 hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.v254817 ℓ) (hinf.fin.v254817 ℓ),
    w542024 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).v254817 ℓ) (hs.v254817 ℓ),
    ENNReal.toReal_add (ha.fin.v254817 ℓ) (hb.fin.v254817 ℓ), mul_add, mul_add]
  rfl

end w133264

open w133264 in
theorem w520974 : w133264 := fun _ =>
  ⟨fun _ h => w851878 h, fun _ _ ha hb =>
    ⟨w767388.v479243 ha hb, w767388.v467638 ha hb, fun _ _ hw => w133705 ha hb hw⟩⟩

end w439130.w906888.v602443.w232644
