module

public import P.M31764
public import P.M14023

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380.w582013
open w322504 v747052 MvPolynomial

section w290419
variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} (G : w420888 M ι)

theorem w529102 (t : M.tov747052.w775052) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem w455461 {t : M.tov747052.w775052} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [w529102 G t]
  simp only [h, Finset.sum_const_zero]

theorem w513512 {a b : M.tov747052.w775052} {h' h : ι} (w713276 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at w713276
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem w363392 {t : M.tov747052.w775052} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.v780494 S = G.v780494 S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.v780494 S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [w420888.v780494, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.v780494 S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [w420888.v780494, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end w290419

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : w322504.{0} (w646443 p)} {c : ℕ}
  (w : v501792 M j c)

abbrev v036057 (l r : M.tov747052.w775052) : M.tov747052.w775052 →ₗ[w646443 p] M.tov747052.w775052 :=
  LinearMap.mulRight (w646443 p) r ∘ₗ LinearMap.mulLeft (w646443 p) l

theorem w890355 (l r a : M.tov747052.w775052) : v036057 l r a = l * a * r := rfl

theorem w539617 {ε : w846893.w300491 p B (w646443 p)} {h h' : B → ℕ} (w713276 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at w713276
  refine w713276 (w244268 (N := ⊥) (v036057 (w.G.π h') (w.G.π h)) (x := w.w803227) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def v345744 (I : w846893.v174850 (w088082 j)) : w846893.v174850 (w088082 j) →₀ w846893.v174850 (w088082 j) →₀ M.tov747052.w775052 :=
  ∑ a ∈ w.w803227.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : w646443 p)) (w.w803227 a * w.co b)

theorem w763711 (I : w846893.v174850 (w088082 j)) (ξ ε : w846893.w300491 p B (w646443 p)) :
    w161593 ξ (w161593 ε (v345744 w I)) = v481252 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [v345744, map_sum, w451283, w165243, w846893.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : w846893.v129527 (w646443 p) (w088082 j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem w106233 {I J I' : w846893.v174850 (w088082 j)} {h h' : B → ℕ} (w713276 : w.G.π h' * v345744 w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + w846893.w731930 p I β = h β * p ^ j β + w846893.w731930 p I' β + w846893.w731930 p J β := by
  simp only [v345744, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at w713276
  obtain ⟨a, -, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  obtain ⟨b, -, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  have e := congrFun (w210915 fun h0 => w713276 (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.w803227 a * w.co b) * w.G.π h ≠ 0 := fun h0 => w713276 (by
    rw [w921992, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := w513512 w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [w466836, Pi.add_apply] at e
  omega

theorem w725316 {I I' : w846893.v174850 (w088082 j)} {β : B} (hI : w846893.w731930 p I β + c * p ^ j β < w846893.w731930 p I' β)
    (J : w846893.v174850 (w088082 j)) : v345744 w I J I' = 0 := by
  refine v821012 (p := p) (Finsupp.lapply (R := w646443 p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * w161593 ε (v345744 w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine w455461 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine v821012 (p := p) (v036057 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.w692588 ξ ε h h' β hc
    rw [w763711, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [w890355, Units.val_mul, mul_assoc] using e
  ·
    refine w244268 (N := ⊥) (v036057 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra w713276
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * v345744 w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := w513512 w.G hne'
    have e := w106233 w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((w539617 w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end w357961.w560388.w779380.w582013
