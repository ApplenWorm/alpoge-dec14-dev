module

public import P.M72910
import P.M12669

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w495053
set_option linter.unusedSectionVars false
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (Z v)] [∀ v, Fintype (W v)] {m : ℕ}

private def v538031 (ord : V → ℕ) (q : V → Fin m) : ℕ := ∑ w, q w * ord w

private theorem w354881 (ord : V → ℕ) (q : V → Fin m) (v : V) :
    ∑ w, w306939 q v w * ord w + ord v = v538031 ord q + ∑ w, ord w := by
  have e (w : V) : (w306939 q v w : ℕ) * ord w + (if w = v then ord w else 0) =
      q w * ord w + ord w := by
    by_cases h : w = v <;> simp [w306939, h] <;> ring
  simpa [v538031, sum_add_distrib] using sum_congr rfl fun w (_ : w ∈ univ) => e w

private theorem w881084 {ord : V → ℕ} {q q' : V → Fin m} {u v : V}
    (h : w306939 q' u = w306939 q v) (huv : ord u < ord v) : v538031 ord q' < v538031 ord q := by
  have h1 := w354881 ord q' u
  have h2 := w354881 ord q v
  rw [h] at h1
  omega

private theorem w589698 {f : (V → Fin (m + 1)) → V → ℝ} (h0 : ∀ t v, 0 ≤ f t v)
    (h1 : ∀ t v, f t v ≤ 1) :
    ∏ t, ∏ v, f t v ≤ ∏ q : V → Fin m, ∏ v, f (w306939 q v) v := by
  refine prod_comm.trans_le ((prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => h0 t v)
    fun v _ => ?_).trans_eq prod_comm)
  rw [← prod_image (f := fun t => f t v) (w872924 v).injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => h0 t v) fun t _ _ => h1 t v

theorem w383285 {G : (∀ v, Z v × W v) → ℚ} {ord : V → ℕ} {h c : ℝ}
    (hG : w417749 G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ}
    (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b)
    (x) :
    |(w982834 r θ (fun _ => G) x : ℝ)| ≤
      Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, hp0, hpd, hps, w139292⟩ := hG
  have hp1 (v : V) (y) : p v y ≤ 1 := (hps v y).trans' (by
    simpa using single_le_sum (fun a _ => hp0 v (Function.update y v (a, (y v).2)))
      (mem_univ (y v).1))
  have hb := w289741 (v538031 ord) (fun q z => ∏ v, p v (w851395 r z x (w306939 q v))) hc
    (fun _ _ => prod_nonneg fun _ _ => hp0 _ _)
    (fun q q' z a w713276 hle => prod_congr rfl fun v _ => hpd v _ _
      (by rw [w359730 r z x a fun e => w713276 (w872924 v e)])
      fun u hu => w359730 r z x a fun e => absurd (w881084 e hu) (not_lt.2 hle))
    fun q z => by
      let F (v : V) (b : Z v) := p v (Function.update (w851395 r z x (w306939 q v)) v
        (b, (w851395 r z x (w306939 q v) v).2))
      have e (a : A) (v : V) :
          p v (w851395 r (Function.update z q a) x (w306939 q v)) = F v (r q a v).1 := by
        refine hpd v _ _ (by simp [F, w430223]) fun u hu => ?_
        have huv := ne_of_apply_ne ord hu.ne
        rw [Function.update_of_ne huv]
        exact w359730 r z x a fun e => by
          simpa [w306939, huv, Fin.ext_iff] using congrFun e u
      rw [sum_congr rfl fun a _ => prod_congr rfl fun v _ => e a v, hr q F]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun b _ => hp0 _ _)
        fun v _ => hps v _)
  rw [Fintype.card_fun, Fintype.card_fin] at hb
  calc _ ≤ _ := w671881 r hθ _ x
    _ ≤ ∑ z, Real.exp h ^ (m + 1) ^ Fintype.card V *
        ∏ q, ∏ v, p v (w851395 r z x (w306939 q v)) :=
      sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => w139292 _).trans (by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (w589698 (f := fun t v => p v (w851395 r z x t))
          (fun _ _ => hp0 _ _) fun _ _ => hp1 _ _) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem w100854 {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) =
      (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  calc _ = ∑ p : (Fin ν → ∀ v, Z v) × (Fin ν → Fin R), ∏ v, f v fun i => p.1 i v :=
        Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl
    _ = (R : ℝ) ^ ν * ∑ b : Fin ν → ∀ v, Z v, ∏ v, f v fun i => b i v := by
        simp [Fintype.sum_prod_type, mul_sum, Fintype.card_fun]
    _ = _ := by
        rw [Fintype.prod_sum]
        exact congrArg _ (Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl)

end w357961.v174784.w495053
