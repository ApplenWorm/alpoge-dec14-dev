import P.M75688
import P.M88735

namespace w595962.v587365

open w242173.K Matrix w807688 w823596.w686899

def v813612 (g r : ℕ) : w529675 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def v219170 (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => v219170 r (c / r ^ g) i, fun i => v219170 r (c % r ^ g) i)

theorem w052294 {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : v219170 m (finFunctionFinEquiv μ) j = μ j := by
  rw [v219170, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem w147086 {g r : ℕ} (b : w529675 (Fin g) r) : w561525.up b = lift g r (v813612 g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (v813612 g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (v813612 g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, w052294, w561525.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem w303307 {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem w133583 {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem w523551 (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem w739677 {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ w823596.w454763.w592268 l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    w823596.w454763.w922530.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def v377247 (w : List w340002) (b : ι) : w340002 := w.getD (e b) 0

theorem w495690 {v : Fin t → w340002} {S : Set (List w340002)} :
    v ∘ e ∈ Submodule.span w340002 (v377247 e '' S) ↔ v ∈ Submodule.span w340002 (w151806 t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft w340002 w340002 e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem w432838 [Fintype ι] {L : List (List w340002)} {S : Set (List w340002)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ v377247 e r = 0) ↔ v ∈ Submodule.span w340002 (v377247 e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ w151806 t r = 0) ↔ v ∈ Submodule.span w340002 (w151806 t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (w151806 t r) e)) (w495690 e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem w208093 (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  w409585 (r := fun a b => p (a, b)) hp hl

theorem w174352 [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := v753035 hl (h := fun a b => decide (p (a, b))) hp.decide

theorem w727730 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem w474244 {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := v622743 hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem w623675 (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => v219170 (r a) (x a) (y a) := v144078 (v964276 hx (pow hr hy)) hr

theorem w103860 (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := v377363 (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem w275881 {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (w573381 : Computable v) := w409585 (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    v219170 (r a) (u a) i - c a * v219170 (s a) (v a) i) (w747957 (by fun_prop) (by fun_prop)) (v377363 hg)
  refine (w912576 (k (v964276 hx (pow hr hg)) (v964276 hy (pow hs hg))) (k (v144078 hx (pow hr hg)) (v144078 hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← w303307 (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem w935832 : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (w573381 : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (v219170 (r a) (u a) i : ℤ) * v219170 (s a) (v a) i :=
    (w911550 (map (v377363 hg) (h := fun a i => (v219170 (r a) (u a) i : ℤ) * v219170 (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact w328574 (k (v964276 hx (pow hr hg)) (v144078 hy (pow hs hg))) (k (v144078 hx (pow hr hg)) (v964276 hy (pow hs hg)))

end w595962.v587365
