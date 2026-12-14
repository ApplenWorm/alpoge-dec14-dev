module

public import P.M61052

@[expose] public section

open Finset

namespace w357961.v100803

open w043413

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w914562 {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    w356815 (w127807 (X := fun _ : κ => X) fun _ => T) (w857491 (Fintype.card κ) T) :=
  w356815.sub' (fun _ f => f ∘ (Fintype.equivFin κ).symm) fun _ =>
    ((Fintype.equivFin κ).symm.prod_comp _).symm

theorem v498345 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    w356815 (w127807 fun i => w857491 (n i) (w595371 (w857491 (a i) S) (w857491 (c i) T)))
      (w595371 (w857491 (∑ i, n i * a i) S) (w857491 (∑ i, n i * c i) T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (n i) × Fin (b i)) ≃ Fin (∑ i, n i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  refine w356815.sub' (fun _ z => (fun p => let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
    fun q => let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x => ?_
  simp only [w127807, w857491, w595371, prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [← Fintype.prod_sigma']
  rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]

def v655071 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem w355171 {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, v655071 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp only [sum_const, card_univ, smul_eq_mul, v655071]

theorem w855400 {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (v655071 ω i) → X v, ∀ x,
      w127807 (X := fun _ => X) (fun l => B (ω l)) x =
        w127807 (fun i => w857491 (v655071 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ f i k => f ((Fintype.equivFin _).symm k).1, fun x => ?_⟩
  simp only [w127807, w857491]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ => Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l => by
    rw [Equiv.symm_apply_apply, l.2]

variable [Nonempty V]

theorem w334726 {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    w476846 (Real.exp (v596482 T * n)) (w857491 m T) (w857491 n T) :=
  (w476846.w423846 hT.1 hT.2 (w995144 T) h).mono ((w205747 (w271042 T) _).trans
    (Real.exp_le_exp.2 (by gcongr; exacts [w271042 T, Nat.sub_le n m])))

theorem w352358.w983708 {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), w352358 (K i * Real.exp (η * n)) (H ^ n) (w857491 n (B i))
      (w857491 n (w595371 (w857491 (a i) S) (w857491 (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    w352358 ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (v596482 S * α) * Real.exp (v596482 T * β)))
      (w127807 (X := fun _ => X) fun l => B (ω l)) (w595371 (w857491 α S) (w857491 β T)) := by
  obtain ⟨g, hg⟩ := w855400 ω B
  have hj : ∑ i, v655071 ω i = j := by simpa using w355171 ω fun _ => 1
  refine ((((w352358.w127807 fun i => h i (v655071 ω i)).w125422
    (v498345 S T (v655071 ω) a c)).w214213 ((w334726 hS ((w355171 ω a).trans_le hα)).w595371
    (w334726 hT ((w355171 ω c).trans_le hβ)))).v121055 g hg).mono
    (by rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])

end w357961.v100803
