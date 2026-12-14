import P.M88574
import P.M89341

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892

def w864268.w874488.w559088 {F : w186652} {A : w864268 F} {r : ℕ} (c : A.w874488 (r + 1)) (e : ℕ)
    (S : Set (A.v294081 (algebraMap F v864631))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) v864631), v178736 τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → v864631, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.w806029 b y)

def w877580 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : w186652) [NumberField F] (A : w864268 F) (r : ℕ) (c : A.w874488 (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), v178736 σ →
    (∀ y : Fin (r + 1) → v864631, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.w806029 P y ∧ Set.range P.left ⊆ X)) → c.w798751 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.v294081 (algebraMap F v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.v294081 (algebraMap F v864631)), Infinite H ∧ c.w559088 (e g) H ∧
        c.w559088 (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, w913095 (σ i) + ∑ j, ∑ l, w913095 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem w714801 {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ) (all : ∀ j, T.w449565 j) :
    w439130.w440548.w462873 fun (P : T.w300491 L) x => T.v753664 P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  w928753 := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.w928753 h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.w400288 h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem w091734 (w290048 : w351732) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : w765373 a B) :
    w877580 a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut w451795 size w433643 w020203 P z hz hP
  refine (h g F A r c V m n σ law hσ cut w451795 size w433643 w020203 P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, w994966⟩ := w290048 F A r c
  have t := w714801 (L := v864631) T all
  have co : w439130.w440548.w462873 fun Q y => c.w806029 Q y :=
    { ne_zero := fun h => t.ne_zero ((w994966 _ _).2 h)
      smul := fun h ht => (w994966 _ _).1 (t.smul ((w994966 _ _).2 h) ht)
      w928753 := fun h h' => t.w928753 ((w994966 _ _).2 h) ((w994966 _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((w994966 _ _).2 h) ((w994966 _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (w994966 Q _).1 h }
  have comm (Q R : A.v294081 (algebraMap F v864631)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) v864631)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (w439130.w440548.w302445 p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, w952731⟩ := @w439130.w440548.w460800 v864631 (Fin (r + 1))
    (A.v294081 (algebraMap F v864631)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.v294081 (algebraMap F v864631))) with mul_comm := comm } co
    (fun i => one _ (w433643 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [w439130.w440548.w363425, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (w020203 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [w439130.w440548.w363425, this]
        exact w451795 Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (w020203 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [w439130.w440548.w363425, this]
        exact w451795 w Q x y hw hQ hx hy)
    P H hH
  have bound := w439130.w440548.w359048 (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep w952731
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.w382262 co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    w952731.w382262 co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem w267846 : w877580 (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  w091734 w221444 w120610

end w630365
