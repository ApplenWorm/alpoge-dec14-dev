import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w570539
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 w439130.E w439130.E.v208099

theorem w343211 : w252127 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w105017, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r w512847 hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.w152852 y ∧ w904492.w327685 y (⌈(a x : ℝ) * S.w397178⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.w967804) ∧
      ∀ P ∈ S.W, ∀ E, w395727 ((P : ℕ) ^ n) Z E p →
        dist (A.w420401 P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.w176568 (S.w004169 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (w512847 x.1).1 (w512847 x.1).2 hπ
  choose y w971534 ly w157196 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.w392597 := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, w061016, hY⟩ := w495990 d y S.hA (r := r) S.one_le w971534
      (fun x => (ly x).v558824 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at w061016
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2) ≤ w858620 S z a := by
    rw [Finset.card_univ, w858620]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => w157196 x
    linarith
  have w597482 := d.w285291 hY.fin
  have hM := w105017 S err (w858620 S z a) S.η hY.w354834 S.w890138 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, w061016, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, w926297⟩ := hM
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have w032394 := w926297 P hP w982678
  have hz := S.w870895 P hP
  have w085608 : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) w085608
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have w220495 : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.w420401 P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.w176568 (S.w004169 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.w392597 : ℝ) * err P) ≤ S.v159054 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left w032394 (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have w488368 : dist (A.w420401 P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.w420401 P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.w392597 : ℝ) * err P) := red
  rw [Finset.card_univ] at w488368
  calc dist (A.w420401 P Y) (S.ζ P E a) ≤ _ := w488368
    _ ≤ _ := add_le_add w220495 hcs
    _ = _ := by ring

end w439130.E.v208099.w727035.w570539
