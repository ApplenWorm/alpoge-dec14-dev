import Mathlib

noncomputable section
namespace w439130.w611278.v651840
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def w321856 (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev w300491 (a : R) (φ : R →+* F) : Type := ((w321856 a).map φ).Point
def w478944 (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : w300491 a φ} {P' Q' : w300491 a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem w294847 {u v : Fin 3 → F} (hu : u ≠ 0) (w573381 : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ w478944 u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 w573381
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem w677782 {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((w321856 a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem w828406 (hΔ : IsUnit (w321856 a).Δ) (e : (w321856 a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : w300491 a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((w321856 a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def w332229 (a : R) (φ : R →+* F) : w300491 a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, w321856])⟩
theorem w615717 : w332229 a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem w718593 : w332229 a φ + w332229 a φ = -w332229 a φ := Point.ext (by
  change (⟦((w321856 a).map φ).add _ _⟧ : PointClass F) = ⟦((w321856 a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, w321856])

def v035323 (P : w300491 a φ) (P' : w300491 a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem v035323.v480196 : v035323 P P' → v035323 (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(w321856 a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem w416847 (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : w478944 y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (w294847 (w677782 h).1 (w677782 h').1).1 (h.symm.trans h') i j)
theorem v035323.w867052 : v035323 P P' → v035323 Q Q' → P' ≠ Q' → v035323 (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(w321856 a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((w294847 (w677782 h').1 (w677782 e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (w416847 hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem v035323.shift (h : v035323 P P') : v035323 (P + w332229 a φ) (P' + w332229 a ρ) := by
  have o : v035323 (w332229 a φ) (w332229 a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (w332229 a ρ) with e | rfl
  · exact h.w867052 hφ o e
  have := (h.w867052 hφ o.v480196 fun q => w615717 (add_eq_left.1 (w718593.trans q.symm))).w867052 hφ o.v480196 (by
      simpa using w615717)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, w718593, w718593, neg_neg, neg_neg] at this
theorem v035323.add (h : v035323 P P') (h' : v035323 Q Q') : v035323 (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.w867052 hφ h' e
  have := ((h.w867052 hφ (h'.shift hφ) (by simpa using w615717)).shift hφ).shift hφ
  simpa only [add_assoc, w718593, neg_add_cancel, add_zero] using this

def w588642 (r : Ideal R) (P : w300491 a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (w321856 a).Δ) [r.IsPrime]
include hΔ
theorem v040221 (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : w300491 a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  w828406 hΔ ((map_equation _ hφ z).1 (w677782 h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem w588642.v121055 : w588642 r P → w588642 r Q → w588642 r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := v040221 hφ hΔ h m
  obtain ⟨_, e'⟩ := v040221 hφ hΔ e n
  obtain ⟨v, p, q⟩ := v035323.add hφ ⟨y, h, h'⟩ (v035323.v480196 ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (w677782 q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem w305471 (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := v040221 hφ hΔ h m
  obtain ⟨v, p, q⟩ := v035323.add hφ ⟨y, h, h'⟩ (v035323.v480196 ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end w439130.w611278.v651840
