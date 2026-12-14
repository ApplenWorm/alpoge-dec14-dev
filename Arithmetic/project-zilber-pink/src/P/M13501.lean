module

public import P.M31764
public import P.M14023

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380.w582013
open w322504 v747052 MvPolynomial

section w290419
variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} (G : w420888 M ι)

theorem w529102 (t : M.tov747052.w775052) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem w455461 {t : M.tov747052.w775052} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [w529102 G t]
  simp [h]

theorem w513512 {a b : M.tov747052.w775052} {h' h : ι} (w713276 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ w713276)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem w363392 {t : M.tov747052.w775052} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.v780494 S = G.v780494 S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.v780494 (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.w861796]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [w420888.v780494, Finsupp.sum]
  refine sub_eq_zero.1 (w455461 G fun i' i => ?_)
  have e1 : G.v780494 S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.w861796 i, G.w051792, key, G.w861796]
  have e2 : G.π i' * G.v780494 S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.w861796 i', G.w051792, Set.inter_comm, key, G.w861796]
  have e : G.π i' * (t * G.v780494 S - G.v780494 S' * t) * G.π i =
      G.π i' * t * (G.v780494 S * G.π i) - G.π i' * G.v780494 S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end w290419

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : w322504.{0} (w646443 p)} {c : ℕ}
  (w : v501792 M j c)

abbrev v036057 (l r : M.tov747052.w775052) : M.tov747052.w775052 →ₗ[w646443 p] M.tov747052.w775052 :=
  LinearMap.mulRight (w646443 p) r ∘ₗ LinearMap.mulLeft (w646443 p) l

theorem w890355 (l r a : M.tov747052.w775052) : v036057 l r a = l * a * r := rfl

theorem w539617 {ε : w846893.w300491 p B (w646443 p)} {h h' : B → ℕ}
    (w713276 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine w713276 ?_
  rw [show (w.U ε)⁻¹.1 = w161593 ε w.w803227 from w.inv_eq ε, ← w890355, ← Submodule.mem_bot (w646443 p)]
  refine w244268 _ (fun I => ?_) ε
  rw [Submodule.mem_bot, w890355]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def v345744 (I : w846893.v174850 (w088082 j)) :
    w846893.v174850 (w088082 j) →₀ w846893.v174850 (w088082 j) →₀ M.tov747052.w775052 :=
  ∑ a ∈ w.w803227.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : w646443 p)) (w.w803227 a * w.co b)

theorem w763711 (I : w846893.v174850 (w088082 j)) (ξ ε : w846893.w300491 p B (w646443 p)) :
    w161593 ξ (w161593 ε (v345744 w I)) = v481252 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [v345744, map_sum, w451283, v481252, w165243, w846893.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : w646443 p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem w106233 {I J I' : w846893.v174850 (w088082 j)} {h h' : B → ℕ}
    (w713276 : w.G.π h' * v345744 w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + w846893.w731930 p I β =
      h β * p ^ j β + w846893.w731930 p I' β + w846893.w731930 p J β := by
  simp only [v345744, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at w713276
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : w646443 p)) (w.w803227 a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (w210915 hs) β
  rw [w466836] at e
  simp only [Pi.add_apply] at e
  rw [w921992, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := w513512 w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem w725316 {I I' : w846893.v174850 (w088082 j)} {β : B}
    (hI : w846893.w731930 p I β + c * p ^ j β < w846893.w731930 p I' β)
    (J : w846893.v174850 (w088082 j)) : v345744 w I J I' = 0 := by
  have key : ∀ ε, (w161593 ε (v345744 w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (w455461 w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine v821012 (p := p)
        (v036057 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (w646443 p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * w161593 ξ _) * w.G.π h = 0
      rw [w763711, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.w692588 ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (w244268 (v036057 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (w646443 p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun w713276 => ?_)
      obtain ⟨k, h1, h2⟩ := w513512 w.G w713276
      have e1 := Nat.mul_le_mul_right (p ^ j β) (w539617 w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := w106233 w h2 β
      rw [add_mul] at e2
      linarith
  exact v821012 (p := p) (Finsupp.lapply (R := w646443 p) I') key J

end w357961.w560388.w779380.w582013
