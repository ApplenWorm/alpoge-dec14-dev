module
public import P.M78173
public import P.M05418

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414
variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

namespace v601116
variable (D : E.v601116) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (w364015 r t + 1)) k}

def w670164 (c' : Fin (w364015 r t + 1) → Fin (w364015 r t + 1) → Fin (w364015 r t + 1) →
      MvPolynomial (Fin (w364015 r t + 1)) k) (a : Fin (w364015 r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ w005195 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → w005195 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (w005195 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.v812463 l (fun m => inl (ξ m) + inr (w005195 m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.v812463 l (fun m => inl (ξ m) + inr (w005195 m)) U m).snd =
      ∑ m, aeval ξ (P m) * w005195 m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem w181787 (hT : ∀ j, T.w449565 j) (w694965 : v178736 ρ') (hC : D.v468098 ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (w364015 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (v724479 r t b₀ b₀ none) ≠ 0) {c : Fin (w364015 r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (v724479 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, w401770, hxs⟩ := D.w117881 w694965 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.v812463 b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (v724479 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show v724479 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.w343667 hT u h1 w401770] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem w565226 (hT : ∀ j, T.w449565 j) (w694965 : v178736 ρ') (hC : D.v468098 ρ') {M : ℕ}
    {c' : Fin (w364015 r t + 1) → Fin (w364015 r t + 1) → Fin (w364015 r t + 1) →
      MvPolynomial (Fin (w364015 r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (w062432 : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (w364015 r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (w532583 : D.w670164 c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (w364015 r t + 1) → L} (hxy : w439130.w408040.v732650 ρ' x y)
    (hl : x (v724479 r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (v724479 r t b l ε) ≠ 0) :
    w398704 M (c' a (v724479 r t l l none)) ∅ (v724479 r t l l none) x y =
      ∑ m, aeval (fun m => x (v724479 r t b m ε) / x (v724479 r t b l ε)) (P m) *
          ((x (v724479 r t b l ε) * y (v724479 r t b m ε) - x (v724479 r t b m ε) * y (v724479 r t b l ε)) /
            x (v724479 r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (v724479 r t l l (some (j, true))) / x (v724479 r t l l (some (j, true))) -
          y (v724479 r t l l none) / x (v724479 r t l l none)) := by
  classical
  obtain ⟨-, w469928⟩ := hxy
  let Z : Fin (w364015 r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have w512847 : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [w277221.w391095, (w469928 i).1, (w469928 i).2]
    simp
  let s : DualNumber L := inl (x (v724479 r t l l none))⁻¹ + inr (-y (v724479 r t l l none) / x (v724479 r t l l none) ^ 2)
  let W : Fin (w364015 r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (v724479 r t l l none))⁻¹ * x m) +
      inr ((y m * x (v724479 r t l l none) - x m * y (v724479 r t l l none)) / x (v724479 r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have w537358 : W (v724479 r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have w899388 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := w694965 i
    rw [w277221.w465852 hd, w512847, mul_zero]
  obtain ⟨Ξ, U, w562068, w738475, w292249⟩ := hC (DualNumber L) l W w537358 w899388
  have w943557 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.w360555 (hT l) w562068 w738475
  have w939007 : ∀ m, W (v724479 r t b m ε) = Ξ m * W (v724479 r t b l ε) := fun m => by
    rw [w292249, w579359, w579359, w562068, one_mul]
    ring
  have w253854 : ∀ j, W (v724479 r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [w292249, w579359, w562068, D.w034093 l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := w532583 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [w562068]) (by simp [w562068])
    (by rw [← w943557]; exact w738475)
  beta_reduce at key
  rw [← w943557, ← w292249] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← w277221.w270494 (hhom a _) (w062432 a _) hl]
  refine key.trans ?_
  have w905690 : IsUnit s := (Units.mkOfMulEqOne s (Z (v724479 r t l l none)) (by simpa [W] using w537358)).isUnit
  have w435328 : ∀ m, Z (v724479 r t b m ε) = Ξ m * Z (v724479 r t b l ε) := fun m => w905690.mul_left_cancel (by
    have h := w939007 m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (v724479 r t b m ε) = (Ξ m).fst * x (v724479 r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (w435328 m)
  have hs : ∀ m, y (v724479 r t b m ε) = (Ξ m).fst * y (v724479 r t b l ε) + (Ξ m).snd * x (v724479 r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (w435328 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (v724479 r t b m ε) / x (v724479 r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (v724479 r t b l ε) * y (v724479 r t b m ε) - x (v724479 r t b m ε) * y (v724479 r t b l ε)) / x (v724479 r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (v724479 r t b l ε)) * hs m + y (v724479 r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (v724479 r t l l (some (j, true))) / x (v724479 r t l l (some (j, true))) - y (v724479 r t l l none) / x (v724479 r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← w253854 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (v724479 r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (v724479 r t l l none) / x (v724479 r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← w253854 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (v724479 r t b m ε) / x (v724479 r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end v601116
end w436414
end w387988.w430892
