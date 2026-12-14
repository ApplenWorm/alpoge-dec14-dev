import P.M17918
import P.M11360
set_option autoImplicit false

noncomputable section
namespace w675311.C
open MvPolynomial w341306 w675311.E w675311.B Set Module

theorem w166121 : w725441 → w207179 := by
  intro o
  obtain ⟨q, w729349, hq⟩ := o.w064673
  refine ⟨_, w186441.v879687 o.w382273 w729349, ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨w002935, R₀, _, _, x₀, w439045, -, w281695, -⟩ ⟨e, -, χ, a, f, w013014, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := w186441.v467982 (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, w561389, w806159⟩ := w186441.v294300 o.w200202 hχ
  have w086941 := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.w689634 N d K R₀ J G x₀ w002935.1 w439045).2.2.2 L (algebraMap K L)
  obtain ⟨w583643, -⟩ := up R j w281695 li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have w650965 := g₂ n d 0 0 w002935
  have mm : ∀ (M : ℕ) (P : v288669 M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have w128421 : w910061 (algebraMap K ℂ) G = w910061 (algebraMap L ℂ) (w910061 (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : v288669 M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [w128421] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : w662836 (gen (w910061 (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.w689634 N d L R J _ _ w650965.1 w583643).1.1
  obtain ⟨t, t₁, t₂⟩ := w186441.w448229 (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) w583643.1.1 w583643.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((w186441.w684590 o.tov119115 w650965.2.1 H).2 u)) (fun H m u z => (w186441.w684590 o.tov119115 w650965.2.1 H).1 ((w583643.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  refine ⟨L, R, inferInstance, w086941, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, w583643.2⟩, t₁, fun z => w013014 (by rw [z, map_zero]), t₂,
    (w561389.trans ((by omega : k ≤ s + 2).trans (Nat.le_mul_of_pos_right _ pos))).trans (Nat.le_add_right _ _),
    fun α => w186441.v952775 (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (w806159 α))⟩
  · exact ((finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul (by omega) dg)).trans (Nat.le_add_right _ _)
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact w583643.1.2 H m u
end w675311.C
