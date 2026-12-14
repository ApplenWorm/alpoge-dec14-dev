module
public import P.M55056

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial TrivSqZeroExt

namespace w277221
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)
  {L : Type} [Field L] [Algebra k L]

theorem w465852 {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at w795580
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w391095 {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem w807959 {P : T.w300491 L} {x : Fin (r + 1) → L} (h : T.v753664 P x) {u : L} (hu : u ≠ 0) : T.v753664 P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem w125448 {P : T.w300491 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.w588642 P j v) : T.v753664 P v := by
  simpa using w816072.w258677 T h one_ne_zero

theorem w354084 {P : T.w300491 L} {x y : Fin (r + 1) → L} (hx : T.v753664 P x) (hy : T.v753664 P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, w855329⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.w928753 w855329 hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem w824842 {P Q : T.w300491 L} {x : Fin (r + 1) → L} (hP : T.v753664 P x) (hQ : T.v753664 Q x) : P = Q := by
  obtain ⟨j, hj, w855329⟩ := hP
  exact T.ext w855329 (w816072.w273894 T hQ (T.w400542 w855329) hj)

variable {ω : w473788 ρ}

theorem v950857 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.w300491 L) :
    ∃ (P' : ω.v294081 L) (x : Fin (r + 1) → L), P'.v753664 x ∧ T.v753664 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.w400288 hx
  obtain ⟨P', hP'⟩ := w473788.v294081.w345183 (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', w125448 T hx⟩

def tov294081 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.w300491 L) : ω.v294081 L :=
  (v950857 T hρ hΛ P).choose

theorem w046570 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.w300491 L) (x : Fin (r + 1) → L) :
    (tov294081 T hρ hΛ P).v753664 x ↔ T.v753664 P x := by
  obtain ⟨x₀, h1, h2⟩ := (v950857 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := w473788.v294081.v753664.w317189 h1 h
    exact w807959 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := w354084 T h2 h
    exact h1.smul hu

theorem w339135 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.w449565 j) :
    Function.Bijective (tov294081 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (v950857 T hρ hΛ P).choose_spec
    have h3 : (tov294081 T hρ hΛ Q).v753664 x := hPQ ▸ h1
    exact w824842 T h2 ((w046570 T hρ hΛ Q x).mp h3)
  · have hrep := w473788.v294081.w627354 P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.v915263
    have hj' : P'.1.rep j ≠ 0 := hj
    have w573381 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.w360555 (hT j) (by simp [hj']) (w573381.v754373 hρ)
    refine ⟨P, w473788.v294081.v753664.ext ((w046570 T hρ hΛ P _).mpr (w125448 T hP)) w573381⟩

def w594519 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.w449565 j) : T.w300491 L ≃ ω.v294081 L :=
  Equiv.ofBijective _ (w339135 T hρ hΛ hT)

theorem w774276 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.w449565 j) (P : T.w300491 L)
    (x : Fin (r + 1) → L) : (w594519 T hρ hΛ hT P).v753664 x ↔ T.v753664 P x :=
  w046570 T hρ hΛ P x

end w277221
end w387988.w430892
