module
public import P.M34349
public import P.M07685
public import P.M40648
public import P.M25785


@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w337074 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (w365541 : ∀ a s, e (Z.v489398 ω a (Z.D s)) = algebraMap _ _ (w639837 ω o w w972207 a (ν s)))
    (w502249 : ∀ I, e (Z.v455516 ω I₀ I) = algebraMap _ _ (w094978 ω o w w972207 ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (w441061 : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.v455516 ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.v455516 ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (w094978 ω o w w972207 ν I₀ (R i))).det ≠ 0) :
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (w321856 : Fin d → T → MvPowerSeries T F),
      (∀ j t, w078076 x w (w321856 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, w321856 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.v489398 ω a (V' j)) =
        algebraMap _ _ (∑ t, w321856 j t * w639837 ω o w w972207 a t)) ∧
      (∀ j I, V' j (Z.v455516 ω I₀ I) = 0) ∧
      ∀ j j', w321856 j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.v455516 ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (w094978 ω o w w972207 ν I₀ (R i))
  have w571516 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => w070465 _ _ _ (w502249 _)
  have w015760 : ∀ i b, w078076 x w (M i b) := fun i b =>
    w078076.v282541 hx hw0 w738511 hw (w238041 ω o hx hw0 w738511 hw w972207 ν I₀ (R i) h₀) _
  let w245618 : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let w878357 : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have w279511 : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (w245618 i j) = algebraMap _ _ (w878357 i j) :=
    fun i j => w571516 i (.inl j)
  have w109572 : MvPowerSeries.constantCoeff w878357.det ≠ 0 := hμ
  have w503485 : IsUnit w878357.det := w248463 w109572
  have w719797 : w245618.det ≠ 0 := w856101 _ w279511 w503485
  have hinv : ∀ i j, e (w245618⁻¹ i j) = algebraMap _ _ (w878357⁻¹ i j) :=
    w176616 _ w279511 w503485
  have w469001 : ∀ i j, w078076 x w (w878357⁻¹ i j) :=
    w078076.v169145 hw0 (fun i j => w015760 i (.inl j)) w109572
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(w245618⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(w878357⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, w571516]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have w919490 : ∀ (p : Prop) [Decidable p],
      w078076 x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using w956822 (x := x) (w := w) (if p then 1 else 0)
  have w010713 : ∀ j b, w078076 x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (w078076.v078602 _ fun l _ => (w469001 i l).mul (w015760 l (.inr j))).v480196
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using w919490 _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let w321856 : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', w321856, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact w078076.v078602 _ fun b _ => (w010713 j b).mul (w919490 _)
  · intro j y Y hy
    exact w328862 Z (fun b y Y hy => w151688 Z w070465 (C b) hy) (hvU j) hy
  · intro j a
    exact w681968 Z ω (fun b a => w490062 Z ω w365541 a (C b)) (hvU j) a
  · intro j
    refine w441061 (V' j) fun i => ?_
    have h := congrFun (w498797 A w719797 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [w321856, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end w387988.w607049
