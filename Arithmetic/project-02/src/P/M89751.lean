module
public import P.M87404
public import P.M83746

public section

namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.w056610.w637777

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace w733139

theorem v707039 (h : w733139 a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.w609506 b)

theorem w496146 (h : w733139 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.v707039 x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem w016201 (h : w733139 a G) (i b : ℕ) : b ≤ G^[i] b := h.w496146 (Nat.zero_le i) le_rfl

theorem w877084 (h : w733139 a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.v707039 (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem v073861 (h : w733139 a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem v049081 (h : w733139 a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.w609506 _)

theorem w522362 (h : w733139 a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.v049081 le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem v422543 (h : w733139 a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : v294081 K F} (hz : w845992 s y z) {x : K}
    (hx : w854558 g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.w496484 ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.v707039 g; omega) hs
  have h₁ := hz x (w968506 hg hx)
  have h₂ := hz x⁻¹ (w968506 hs inv)
  rw [w557432 z h₁, w557432 z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem w770456 (h : w733139 a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : w790775 a P T)
    (hD : w798481.w360299 P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, w854558 g (P.x ∘ T) (u l)) :
    w854558 (G^[4] g) (P.x ∘ T) (P.w965591 u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.w496484 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, w854558 (G (G (G g))) (P.x ∘ T) (P.w107538 j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have w107538 := law.deriv (G g) (P.w107538 j) (u i) (fun l => by
      change w854558 _ _ (P.w107538 j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (w968506 (h.w016201 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ w107538 (w968506 (h.w016201 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end w733139

namespace v155653

theorem le (h : v155653 a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.w496146 hi hb).trans (h.2 b')

theorem w324033 (h : v155653 a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.w496146 hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end v155653

end w439130.w777336
