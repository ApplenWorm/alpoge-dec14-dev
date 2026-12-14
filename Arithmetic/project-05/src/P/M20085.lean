module
public import P.M40309

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial w439130.w408040
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem w131160 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private def w220306 {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section w220306
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem w828871 (x y : σ → L) (P Q : MvPolynomial σ k) :
    w220306 x y (P + Q) = w220306 x y P + w220306 x y Q := by
  simp [w220306, mul_add, Finset.sum_add_distrib]

private theorem w356784 (x y : σ → L) (P Q : MvPolynomial σ k) :
    w220306 x y (P - Q) = w220306 x y P - w220306 x y Q := by
  simp [w220306, mul_sub, Finset.sum_sub_distrib]

private theorem w984290 (x y : σ → L) (P Q : MvPolynomial σ k) :
    w220306 x y (P * Q) = aeval x P * w220306 x y Q + aeval x Q * w220306 x y P := by
  simp only [w220306, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem w651834 [DecidableEq σ] (x y : σ → L) (i : σ) :
    w220306 x y (X i : MvPolynomial σ k) = y i := by
  simp only [w220306, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem w042866 (x y : σ → L) (c : k) : w220306 x y (C c : MvPolynomial σ k) = 0 := by
  simp [w220306]

private theorem w409056 [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : w220306 x y (rename f P) = w220306 (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, w042866, w042866]
  | add p q hp hq => rw [map_add, w828871, w828871, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, w984290, w984290, w651834, w651834, hp, aeval_rename]
    simp

end w220306

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem w456722 {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (v382616 S r (l, κ)) := by
  rw [← (v382616 S r).sum_comp, Fintype.sum_prod_type]

private theorem w913359 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : w408743 S} :
    v382616 S r (l, κ') ∈ w864640 Λ (v382616 S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [w864640, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem w894431 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : w728480 (w864640 (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (v382616 S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (v382616 S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : v382616 S r (o, κ) ∈ w864640 (S := S) Λ (v382616 S r (o, κ)) := w913359.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra w713276
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 w713276
  have : v382616 S r (l, none) ∈ w864640 (S := S) Λ (v382616 S r (o, none)) := w913359.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem v015178 (l : Fin (r + 1)) (κ : w408743 S) (l' : Fin (r + 1)) (κ' : w408743 S) :
    x (v382616 S r (l, κ)) * x (v382616 S r (l', κ')) = x (v382616 S r (l, κ')) * x (v382616 S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem w317484 (i : ι) (κ : w408743 S) : aeval (fun m => x (v382616 S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem w014606 (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (v382616 S r (b, v952775 s t)) * x (v382616 S r (b, den s t)) = x (v382616 S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, v748800, Y, v952775, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, v748800, Y, v952775, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem w793619 {b : Fin (r + 1)} (hb : x (v382616 S r (b, none)) ≠ 0) (κ : w408743 S) :
    x (v382616 S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (v382616 S r (b, some (s, 0))) * x (v382616 S r (b, some (s, 1))) ≠ 0 := by
      have := w014606 hx b s 0
      simp only [v952775, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (v382616 S r (b, some (s, 2))) * x (v382616 S r (b, some (s, 3))) ≠ 0 := by
      have := w014606 hx b s 1
      simp only [v952775, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem w841187 {o : Fin (r + 1)} (ho : x (v382616 S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : w408743 S}
    (hb : x (v382616 S r (b, κ)) ≠ 0) : x (v382616 S r (b, none)) ≠ 0 := by
  intro h
  have := v015178 hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem w209131 {y : Fin (dim S r + 1) → L} (hxy : v732650 (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : w408743 S) (l' : Fin (r + 1)) (κ' : w408743 S) :
    y (v382616 S r (l, κ)) * x (v382616 S r (l', κ')) + x (v382616 S r (l, κ)) * y (v382616 S r (l', κ')) -
      y (v382616 S r (l, κ')) * x (v382616 S r (l', κ)) - x (v382616 S r (l, κ')) * y (v382616 S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change w220306 x y _ = 0 at this
  simp only [eqns, Y, w356784, w984290, w651834, aeval_X] at this
  linear_combination this

private theorem w681965 {y : Fin (dim S r + 1) → L} (hxy : v732650 (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (v382616 S r (o, none)) ≠ 0) :
    v732650 ρ (fun m => x (v382616 S r (m, none))) (fun m => y (v382616 S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨w317484 (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change w220306 x y _ = 0 at this
  simp only [eqns] at this
  rw [w409056] at this
  exact this

private theorem w647116 (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    w398704 M c Λ b X (fun m => W m + t * X m) = w398704 M c Λ b X W + t * w398704 M c Λ b X X := by
  simp only [w398704]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem w248037 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : w473788 ρ) {o : Fin (r + 1)}
    (w122053 : ω.Λ o = ∅) (ho : x (v382616 S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : w408743 S}
    (hj : x (v382616 S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    w398704 (ω.M + 1) (coeff ω (w945867 S ω.g (.inl a)) (v382616 S r (b, κ))) (w864640 ω.Λ (v382616 S r (b, κ)))
      (v382616 S r (b, κ)) x y =
    w398704 ω.M (ω.c a b) (ω.Λ b) b (fun m => x (v382616 S r (m, none)))
      (fun m => y (v382616 S r (m, κ)) * x (v382616 S r (b, none)) / x (v382616 S r (b, κ))) := by
  have w755456 := w841187 hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (v382616 S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => w317484 hx i none) ⟨o, w122053, ho⟩ b w755456
  have hcol : (x ∘ fun m => v382616 S r (m, κ)) =
      (x (v382616 S r (b, κ)) / x (v382616 S r (b, none))) • fun m => x (v382616 S r (m, none)) := by
    funext m
    have := v015178 hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if v382616 S r (l, κ) ∈ w864640 ω.Λ (v382616 S r (b, κ)) then
      x (v382616 S r (b, κ)) / x (v382616 S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (v382616 S r (b, none)) / x (v382616 S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (w913359.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := v015178 hx l κ b none
      have w308160 := hunit l hl
      have w060664 := w793619 hx w308160 κ
      rw [div_eq_div_iff w060664 w308160]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases w913359.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (w945867 S ω.g (.inl a)) (v382616 S r (b, κ)) (v382616 S r (l, κ'))) *
      (if v382616 S r (l, κ') ∈ w864640 ω.Λ (v382616 S r (b, κ)) then x (v382616 S r (b, κ)) / x (v382616 S r (l, κ')) else 1) *
      y (v382616 S r (l, κ')) = x (v382616 S r (b, κ)) ^ (ω.M + 2) / x (v382616 S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (v382616 S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (v382616 S r (b, none)) / x (v382616 S r (l, none)) else 1) *
        (y (v382616 S r (l, κ)) * x (v382616 S r (b, none)) / x (v382616 S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, w721920, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, w721920, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      w131160 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [w398704]
  rw [w456722, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ w755456), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ w755456)]
  ring

private theorem w254719 (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : w473788 ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (w908846 : ∀ κ, x (v382616 S r (b, κ)) ≠ 0) (κ : w408743 S) (y : Fin (dim S r + 1) → L) :
    w398704 (ω.M + 1) (coeff ω (w945867 S ω.g (.inr (s, t))) (v382616 S r (b, κ))) (w864640 ω.Λ (v382616 S r (b, κ)))
      (v382616 S r (b, κ)) x y =
    y (v382616 S r (b, v952775 s t)) / x (v382616 S r (b, v952775 s t)) - y (v382616 S r (b, none)) / x (v382616 S r (b, none)) := by
  have w713276 : (b, (none : w408743 S)) ≠ (b, v952775 s t) := by simp [v952775]
  simp only [w398704]
  rw [Fintype.sum_eq_add (v382616 S r (b, none)) (v382616 S r (b, v952775 s t)) ((v382616 S r).injective.ne w713276) ?_]
  · have hnd := w014606 hx b s t
    have h0 := w908846 none
    have hn := w908846 (v952775 s t)
    have hj := w908846 κ
    rcases κ with _ | w269957
    · have e1 : (if v382616 S r (b, none) ∈ w864640 ω.Λ (v382616 S r (b, none)) then
          x (v382616 S r (b, none)) / x (v382616 S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : v382616 S r (b, v952775 s t) ∉ w864640 ω.Λ (v382616 S r (b, none)) := by
        rw [w913359]; simp [v952775]
      have hd : x (v382616 S r (b, den s t)) = x (v382616 S r (b, none)) ^ 2 / x (v382616 S r (b, v952775 s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, w092649, if_true, Ne.symm w713276, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : v382616 S r (b, none) ∈ w864640 ω.Λ (v382616 S r (b, some w269957)) := w913359.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : v382616 S r (b, v952775 s t) ∈ w864640 ω.Λ (v382616 S r (b, some w269957)) := w913359.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, w092649, if_true, Ne.symm w713276, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (v382616 S r).surjective j
    have w860464 : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, v952775 s t) := fun h => h2 (by rw [h])
    simp [coeff, w092649, w860464, h2']

private theorem w711454 {y : Fin (dim S r + 1) → L} (hxy : v732650 (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : w408743 S} (w755456 : x (v382616 S r (b, none)) ≠ 0) (hj : x (v382616 S r (b, κ)) ≠ 0) :
    (fun m => y (v382616 S r (m, κ)) * x (v382616 S r (b, none)) / x (v382616 S r (b, κ))) =
      fun m => y (v382616 S r (m, none)) + (y (v382616 S r (b, κ)) / x (v382616 S r (b, κ)) -
        y (v382616 S r (b, none)) / x (v382616 S r (b, none))) * x (v382616 S r (m, none)) := by
  funext m
  have Mi := v015178 (fun i => (hxy.2 i).1) m κ b none
  have D := w209131 hxy m κ b none
  have key : y (v382616 S r (m, κ)) * x (v382616 S r (b, none)) * x (v382616 S r (b, none)) =
      y (v382616 S r (m, none)) * x (v382616 S r (b, none)) * x (v382616 S r (b, κ)) +
      (y (v382616 S r (b, κ)) * x (v382616 S r (b, none)) - x (v382616 S r (b, κ)) * y (v382616 S r (b, none))) *
        x (v382616 S r (m, none)) := by
    linear_combination x (v382616 S r (b, none)) * D - y (v382616 S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ w755456, key]
  field_simp

end Values

theorem w837131 (ω : w473788 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (w945867 S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, w721920]
    split_ifs
    · have h := (isHomogeneous_X k (v382616 S r (((v382616 S r).symm j).1, ((v382616 S r).symm j).2))).mul
        ((ω.homogeneous a ((v382616 S r).symm j).1 ((v382616 S r).symm j').1).rename_isHomogeneous
          (f := fun m => v382616 S r (m, ((v382616 S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, w092649]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem w301071 (ω : w473788 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : w728480 (w864640 ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ w864640 ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, w122053, ho⟩ := w894431 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (v382616 S r).surjective b
  have w755456 := w841187 hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (v382616 S r).surjective l
  rcases w913359.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact w793619 hx (ω.unit L _ (fun i => w317484 hx i none) ⟨o, w122053, ho⟩ b w755456 l hl) κ'
  · exact w793619 hx w755456 κ'

theorem w079203 (ω : w473788 ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : w728480 (w864640 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    w398704 (ω.M + 1) (coeff ω a b) (w864640 ω.Λ b) b x x = 0 := by
  obtain ⟨o, w122053, ho⟩ := w894431 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (v382616 S r).surjective b
  obtain ⟨a, rfl⟩ := (w945867 S ω.g).surjective a
  have w755456 := w841187 hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [w248037 hx ω w122053 ho a hb]
    have : (fun m => x (v382616 S r (m, κ)) * x (v382616 S r (b, none)) / x (v382616 S r (b, κ))) =
        fun m => x (v382616 S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact v015178 hx m κ b none
    rw [this]
    exact ω.w049674 L _ (fun i => w317484 hx i none) ⟨o, w122053, ho⟩ a b w755456
  · rw [w254719 hx ω s t (w793619 hx w755456), div_self (w793619 hx w755456 _), div_self w755456, sub_self]

theorem w021301 (ω : w473788 ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : v732650 (eqns (S := S) ρ) x y) (hint : w728480 (w864640 ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    w398704 (ω.M + 1) (coeff ω a b) (w864640 ω.Λ b) b x y = w398704 (ω.M + 1) (coeff ω a b') (w864640 ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, w122053, ho⟩ := w894431 hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (v382616 S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (v382616 S r).surjective b'
  obtain ⟨a, rfl⟩ := (w945867 S ω.g).surjective a
  have w755456 := w841187 hx ho hb
  have w126840 := w841187 hx ho hb'
  have hX : ∀ i, aeval (fun m => x (v382616 S r (m, none))) (ρ i) = 0 := fun i => w317484 hx i none
  rcases a with a | ⟨s, t⟩
  · rw [w248037 hx ω w122053 ho a hb, w248037 hx ω w122053 ho a hb', w711454 hxy w755456 hb, w711454 hxy w126840 hb',
      w647116, w647116, ω.w049674 L _ hX ⟨o, w122053, ho⟩ a b w755456,
      ω.w049674 L _ hX ⟨o, w122053, ho⟩ a b' w126840, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (w681965 hxy ho) ⟨o, w122053, ho⟩ a b b' w755456 w126840
  · rw [w254719 hx ω s t (w793619 hx w755456), w254719 hx ω s t (w793619 hx w126840)]
    have Mi := v015178 hx b (v952775 s t) b' none
    have D := w209131 hxy b (v952775 s t) b' none
    rw [div_sub_div _ _ (w793619 hx w755456 _) w755456, div_sub_div _ _ (w793619 hx w126840 _) w126840,
      div_eq_div_iff (mul_ne_zero (w793619 hx w755456 _) w755456) (mul_ne_zero (w793619 hx w126840 _) w126840)]
    linear_combination x (v382616 S r (b, none)) * x (v382616 S r (b', v952775 s t)) * D -
      (y (v382616 S r (b, none)) * x (v382616 S r (b', v952775 s t)) + y (v382616 S r (b', v952775 s t)) * x (v382616 S r (b, none))) * Mi

end w387988.w430892.w064250
