module

public import P.M32402

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w855045

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916

open w757656

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w697677 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, w904492.w327685 (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (w779527 k b) ⊕ Fin (k * b)) ≃ Fin (w779527 k (2 * b)),
      w528054 h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).w530411 ((w528054 h E u b).w530411 (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (w223589 L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply v747052.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [w779527])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have w055743 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, w904492.w327685 (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, w904492.w327685 (u v) c) →
      w528054 h E u c = v747052.Sub.v663963 (toF (w128421 E c)) (⨅ v, w206966 E u v (c : ℤ) (w779527 k c)) := fun c hc => by
    unfold w528054
    rw [w805038 h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have w435328 : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have w619914 : ∀ v, w206966 E u v ((2 * b : ℕ) : ℤ) (w779527 k (2 * b)) ≤ w904492.w327440.v272779 (E.g v) Z (w779527 k (2 * b)) :=
    fun v => w222304 (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      v089970 h.W.M.W (w296623 E b) y ∈ (w206966 E u v ((2 * b : ℕ) : ℤ) (w779527 k (2 * b))).1 := fun v y => by
    rw [w632902 E hk, w963817]
    have hle := w147940 E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact v747052.Sub.v186788.mp hle (v747052.Sub.v501117.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have w081952 : ∀ v (y : Fin (k * b) → h.W.M.W),
      v089970 h.W.M.W (w296623 E b) y ∈ (w904492.w327440.v272779 (E.g v) Z (w779527 k (2 * b))).1 := fun v y => by
    rw [w632902 E hk, w963817]
    have hle := w147940 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact v747052.Sub.v186788.mp hle (v747052.Sub.v501117.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (w779527 k b) → h.W.M.W),
      v089970 h.W.M.W (w244853 E b) y ∈ (w904492.w327440.v272779 (E.g v) Z (w779527 k (2 * b))).1 := fun v y => by
    rw [w003634 E hk, w963817]
    have hle := w174840 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact v747052.Sub.v186788.mp hle (v747052.Sub.v501117.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (w779527 k b) → h.W.M.W),
      v089970 h.W.M.W (w244853 E b) y ∈ (w206966 E u v ((2 * b : ℕ) : ℤ) (w779527 k (2 * b))).1 ↔
        v089970 h.W.M.W (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) y ∈ (w206966 E u v (b : ℤ) (w779527 k b)).1 :=
    fun v y => by
      rw [w003634 E hk, w963817, ← w365041 E hk h₀ u b v, v747052.Sub.v205885]
  have w427030 : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, v089970 h.W.M.W (w259276 E b) y ∈ (w904492.w327440.v272779 (E.g v) Z (w779527 k (2 * b))).1) → y = 0 := by
    intro y H
    let w101995 : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      w904492.w042289.w270753 (fun m : Fin (k * b) => w815489 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have w513829 : ∀ v, v089970 h.W.M.W (w904492.w194193 (E.g v) b (k * b)) (v089970 h.W.M.W w101995 y) = 0 := fun v => by
      have h1 := H v
      rw [w492278 E hk, w963817, ← v747052.Sub.v205885, w286274 E h₀ b v w435328,
        w904492.w327440.w664210 (E.det v) w435328 (q := b) (by simp [Z]) (k * b),
        w959527 (U := Z) (q := b) (fun j hj => by simp [Z, hj]), v747052.Sub.v205885, v747052.Sub.v254729,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := w885292 E.g E.det E.w560302 b (k * b) (by simp [mul_comm]) _ w513829
    refine w003612 w101995 (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [w101995, w904492.w042289.w270753]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [w101995, w904492.w042289.w270753]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (w270020 E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (w779527 k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, v089970 h.W.M.W (toF (w128421 E (2 * b)) : Matrix (Fin (w779527 k (2 * b))) (Fin (w779527 k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (w206966 E u v ((2 * b : ℕ) : ℤ) (w779527 k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).w530411 ((v747052.Sub.v663963 (toF (w128421 E b))
        (⨅ v, w206966 E u v (b : ℤ) (w779527 k b))).w530411 (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [w400775, v747052.Sub.w509559, v747052.Sub.w509559, v747052.Sub.v909321, v747052.Sub.v254729, v747052.Sub.v205885,
      w904492.w042289.v048871, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := w427030 _ fun v => by
        have hs := v747052.Sub.v186788.mp (w619914 v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (w081952 v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [w883580.Field.w522079.w067265, hG (2 * b) hu2, hG b hu]
  apply v747052.Sub.ext
  intro x
  rw [v747052.Sub.w708436, v747052.Sub.v205885, w904492.w042289.v048871]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end w920300.v493898.w704916.w855045
