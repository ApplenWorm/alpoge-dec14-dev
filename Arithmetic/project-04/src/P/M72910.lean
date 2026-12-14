module

public import P.M95056
public import P.M09279

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w495053
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def w851395 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2) (t : V → Fin (m + 1)) (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, w306939 q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def w982834 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : v810589 V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (w851395 r z x t)

theorem w430223 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2) (q : V → Fin m) (v : V) :
    w851395 r z x (w306939 q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, w306939 q' v = w306939 q v := ⟨q, rfl⟩
  rw [w851395, dite_eq_left h, w872924 v h.choose_spec]

theorem w915283 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2) (s : v810589 V m) :
    w851395 r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2

theorem w359730 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2) {q : V → Fin m} (a : A)
    {t : V → Fin (m + 1)} {v : V} (h : w306939 q v ≠ t) :
    w851395 r (Function.update z q a) x t v = w851395 r z x t v := by
  by_cases ht : ∃ q' : V → Fin m, w306939 q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [w430223, w430223, Function.update_of_ne fun e => h (by rw [e])]
  · rw [w851395, w851395, dite_eq_right ht, dite_eq_right ht]

theorem w275795 {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    w982834 r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, w982834 r θ fun t => G (c t) := by
  funext x
  simp only [w982834, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem w113555 {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : w982834 r θ G ≠ 0) (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]

variable {θ}

theorem w671881 (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : v810589 V m, Ξ s.1.2) :
    |(w982834 r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (w851395 r z x t) : ℝ)| := by
  rw [w982834, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]

theorem w477492 (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} {N : ℕ}
    {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) (x : ∀ s : v810589 V m, Ξ s.1.2) :
    ∃ n : ℤ, w982834 r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have w425588 (q a) : ∃ k : ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using w425588
  refine ⟨∑ z : (V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (w851395 r z x t), ?_⟩
  simp only [w982834, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]

variable {w914793 Wo : V → Type} [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)] {R ν : ℕ} (T : (∀ v, w914793 v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, w914793 v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, w914793 v) × Fin R) → ℚ)

theorem w871900 : ((w378154 T m R).w857491 ν).v038025 u θ =
    w982834 (Ξ := fun v => Fin ν → w914793 v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => w857491 ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold w851395
  split_ifs <;> rfl

theorem w711981 (x) : ((w378154 T m R).w857491 ν).v038025 u θ x =
    w982834 (Ξ := fun v => (Fin ν → w914793 v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => w593968 ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold w851395
  split_ifs <;> rfl

end w357961.v174784.w495053
