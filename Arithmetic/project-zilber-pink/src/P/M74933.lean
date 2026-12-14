import P.M46436
import P.M31208

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def w682469 {ι : Type} (K : Subfield ℂ) (f : (ι → ℂ) → ℂ) : Prop := ∃ P, Over K P ∧ ∀ x, f x = eval x P
namespace w682469
variable {ι : Type} {K : Subfield ℂ} {f f' : (ι → ℂ) → ℂ}
theorem v910903 (i : ι) : w682469 K fun x => x i := ⟨X i, w701656 K i, fun _ => (eval_X _).symm⟩
theorem const {c : ℂ} (h : c ∈ K) : w682469 K fun _ : ι → ℂ => c := ⟨C c, w172925 h, fun _ => (eval_C _).symm⟩
theorem mul (h : w682469 K f) (h' : w682469 K f') : w682469 K fun x => f x * f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P * Q, a.mul c, fun x => by rw [map_mul, ← b, ← d]⟩
theorem add (h : w682469 K f) (h' : w682469 K f') : w682469 K fun x => f x + f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P + Q, fun m => by simpa using add_mem (a m) (c m), fun x => by rw [map_add, ← b, ← d]⟩
theorem v121055 (h : w682469 K f) (h' : w682469 K f') : w682469 K fun x => f x - f' x := by
  simpa [sub_eq_add_neg] using h.add ((const (neg_mem K.one_mem)).mul h')
theorem v078602 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, w682469 K (f a)) : w682469 K fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.zero_mem
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem v227210 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, w682469 K (f a)) : w682469 K fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.one_mem
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : (ι → ℂ) → Matrix n n ℂ} (h : ∀ i j, w682469 K fun x => A x i j) :
    w682469 K fun x => (A x).det := by
  simp only [det_apply']
  exact v078602 _ fun σ => (const (intCast_mem K _)).mul (v227210 _ fun i => h _ _)
theorem ev {σ : Type} {P : MvPolynomial σ ℂ} (hP : Over K P) {e : (ι → ℂ) → σ → ℂ} (h : ∀ k, w682469 K fun x => e x k) :
    w682469 K fun x => eval (e x) P := by
  choose Q h1 h2 using h
  exact ⟨bind₁ Q P, w890535 hP Q h1, fun x => by rw [w979088]; simp only [← h2]⟩
theorem v054060 (h : w682469 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : w978083 K 𝒰 x ξ) :
    f ξ = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = 0 := by
  obtain ⟨P, b, c⟩ := h
  simp only [c]; exact a P b
theorem eq (h : w682469 K f) (h' : w682469 K f') {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : w978083 K 𝒰 x ξ) :
    f ξ = f' ξ ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = f' (x m) := by
  simpa only [sub_eq_zero] using (h.v121055 h').v054060 a
theorem v164908 (h : w682469 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : w978083 K 𝒰 x ξ) :
    f ξ ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) ≠ 0 := by
  rw [Ne, h.v054060 a]; exact Ultrafilter.eventually_not.symm
end w682469
theorem Over.mono {σ : Type} {K K' : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (e : K ≤ K') : Over K' P :=
  fun m => e (h m)
theorem Over.v282541 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (k : σ) : Over K (pderiv k P) := by
  obtain ⟨Q, rfl⟩ := v109832.1 h
  exact v109832.2 ⟨MvPolynomial.pderiv k Q, pderiv_map.symm⟩
theorem w986863 (σ : Type) [Fintype σ] (K : Subfield ℂ) [Countable K] : {P : MvPolynomial σ ℂ | Over K P}.Countable := by
  have : Countable (MvPolynomial σ K) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact (Set.countable_range (MvPolynomial.map K.subtype)).mono fun P h => v109832.1 h
theorem w080072 {σ : Type} [Fintype σ] {x : ℂ → σ → ℂ} {x' : σ → ℂ} {t : ℂ}
    (h : ∀ k, HasDerivAt (fun s => x s k) (x' k) t) (P : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) P) (∑ k, eval (x t) (pderiv k P) * x' k) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (h i) using 1
    have : ∀ k, eval (x t) (pderiv k (p * X i)) * x' k =
        eval (x t) (pderiv k p) * x' k * x t i + if k = i then eval (x t) p * x' k else 0 := fun k => by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
      by_cases e : k = i
      · rw [e, pderiv_X_self, if_pos rfl, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm e), if_neg e, map_zero]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
theorem w239122 {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → σ → ℂ} {w : E}
    (h : ∀ k, AnalyticAt ℂ (fun s => x s k) w) (P : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun s => eval (x s) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (h i)
end w228282
