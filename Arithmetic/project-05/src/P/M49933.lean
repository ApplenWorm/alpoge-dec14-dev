module

public import P.M27089

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def w361913 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem w805823 (c : A → L) (a : Fin n → A) (l : L) : w361913 c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem w508539 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * w361913 c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, w361913]

theorem w752577 (c : A → L) {a b : Fin n → A} (h : w361913 (fun x => x) a = w361913 (fun x => x) b) :
    w361913 c a = w361913 c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (w361913 c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * w361913 (fun x => x) a x :=
    fun a l => by rw [← w508539 (fun x => x) a fun x => if c x = l then 1 else 0]; simp [w361913]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem w235441 {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (w221876 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    w356815 R T := by
  classical
  refine w356815.v121055 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, w573381⟩ := not_forall.1 hp
    rw [w221876 x hp, prod_eq_zero (mem_univ v) (by simp [w573381]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem w073928 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, w361913 (c v) (z v) = τ v) :
    v804236 c T n τ z = w857491 n T z := ite_eq_left fun v l => congrFun (h v) l

theorem w202643 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, w361913 (c v) (z v) = τ v) :
    v804236 c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem w906849 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : v804236 c T n τ z ≠ 0) :
    ∀ v, w361913 (c v) (z v) = τ v := by_contra fun h' => h (w202643 c T h')

theorem w680411 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : v804236 c T n τ z ≠ 0) : w857491 n T z ≠ 0 :=
  w073928 c T (w906849 h) ▸ h

theorem w401327 [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, w361913 (c v) (z v) = τ v) : w287727 β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [w508539, h]

theorem w393889 (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : w356815 (v804236 c T n τ) (w857491 n T) :=
  w235441 (fun _ a => a) (fun v a => w361913 (c v) a = τ v) (fun _ => w073928 c T)
    fun _ => w202643 c T

def v530034 (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨w361913 (c v) (z v) l, w805823 ..⟩

theorem w406561 {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    v530034 c z = τ ↔ ∀ v, w361913 (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, v530034]

theorem w567019 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, w361913 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (v530034 c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (w406561.2 h).symm) (by simp)

theorem w538721 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), v804236 c T n (fun v l => τ v l) = w857491 n T := by
  funext z
  rw [w567019 (c := c) _ fun _ _ => w202643 c T]
  exact w073928 c T fun _ => rfl

theorem w277941 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def v431274 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem w686014 {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => v431274 (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [v431274, Function.uncurry]

theorem w444307 {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (w857491 (m * n) T fun v => v431274 (X v) m n (z v)) = w857491 m (w857491 n T) z := w686014 T z

theorem v274935 {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (v431274 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [v431274, Function.uncurry]

end w357961.v174784
