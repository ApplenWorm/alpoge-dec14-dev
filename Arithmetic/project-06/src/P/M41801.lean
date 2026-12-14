module

public import P.M72448
public import P.M62638
public import P.M37214

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace w043413

noncomputable def v596482 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem w271042 (T : (∀ v, Y v) → ℚ) : 0 ≤ v596482 T := sum_nonneg fun _ _ => abs_nonneg _

theorem w995144 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ v596482 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem w272604 (n : ℕ) (T : (∀ v, Y v) → ℚ) : v596482 (w857491 n T) = v596482 T ^ n := by
  rw [v596482, v596482, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [w857491, abs_prod, Equiv.piComm]

theorem w986462 (n : ℕ) (T : (∀ v, Y v) → ℚ) : v596482 (w857491 n T) ≤ Real.exp (v596482 T * n) :=
  (w272604 n T).trans_le (w205747 (w271042 T) n)

theorem w038163 (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def v208223 (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem w798291 (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    w857491 l (w857491 m T) z = w857491 (l * m) T fun v => v208223 l m _ (z v) := by
  simp only [w857491]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [v208223]

theorem w979757 (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, w857491 (l * m + r) S x = w857491 r S (fun v => g₀ v (x v)) * w857491 l (w857491 m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (v208223 l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [w798291, mul_comm (w857491 r S _)]
  simp only [Equiv.apply_symm_apply, w857491, Fin.prod_univ_add]

theorem w037212 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    w857491 n (w595371 S T) z = w595371 (w857491 n S) (w857491 n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [w857491, w595371, prod_mul_distrib]

theorem w581390 {A : Type} [DecidableEq A] (n : ℕ) :
    w857491 n (w472680 (A := A) (univ : Finset V)) = w472680 (A := Fin n → A) univ := by
  funext z
  simp only [w857491, w472680, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end w043413

open w043413

variable {O : w724855} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem w186463.mono {θ acc acc' : ℝ} {J : ℕ} (h : w186463 θ acc J S T) (ha : acc ≤ acc') :
    w186463 θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem w451035.w425068 (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      w118812 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (w857491 n S) (w857491 n T)) :
    w451035 O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with w018422
  have w731433 : 0 < η' := by positivity
  refine ((w724855.w855058.w267601 (h η' w731433) one_le_two).v873474 (O.w826954 ((9 + 4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨w177481, h⟩, hn⟩ θ
  obtain ⟨a, ha, w032394⟩ := w480219 w731433 hC (by linarith) hn
  obtain ⟨J, w513829, hA⟩ := (h θ).w179168 (hT.w857491 n) a
  refine ⟨J, w513829.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, w018422]
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl w032394).trans (w412451 (by linarith) le_rfl)

theorem w451035.w520727 (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.w855058 fun C n => ∀ θ : ℝ,
      w118812 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (w857491 n S) (w857491 n T)) : w451035 O S T :=
  w451035.w425068 hT fun η hη => ((h η hη).v873474 (O.w826954 (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (w703408 hη hn.2))

theorem w451035.approx (h : w451035 O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      w118812 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (w857491 n S) (w857491 n T) := by
  refine ⟨v596482 T, w271042 T, fun η hη => w724855.w855058.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, w513829, hA⟩ := hn θ
  exact (hA.w414408 (Real.one_le_exp (mul_nonneg (w271042 T) n.cast_nonneg)) (w986462 n T)).mono le_rfl w513829 le_rfl

end w357961
