module
public import P.M01690
public import P.M58801
import P.M87969

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def v602423 : v129527 K (w158898 2 (m + 1)) →ₐ[K] v129527 K (w949607 (m + 1)) :=
  ev K _ ![w317477 p (w949607 (m + 1)) K 0, w317477 p (w949607 (m + 1)) K 1]

def w496140 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (v129527 K (w949607 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ

def w935308 (v : Fin 3) (θ : ℝ) : Submodule K (v129527 K (w949607 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, w084218 _ K (w664217 p K (w660062 v z)) (w502878 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem w352259 : v602423 p K m = ev K _ fun k => w317477 p (w949607 (m + 1)) K (w270500.w085426 k) := by
  unfold v602423
  congr 1
  funext k
  fin_cases k <;> rfl

theorem w414860 {ω : Fin 7 → ℝ} {γ : ℝ} {P : v129527 K (w158898 2 (m + 1))} (h : P ∈ w271546 p _ K ![ω 0, ω 1] γ) :
    v602423 p K m P ∈ w271546 p _ K ω γ := by
  have hω : (fun k => ω (w270500.w085426 k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [w352259, w270500.w195429 (w270500.w571483 (m + 1))]
  exact w270500.w682818 _ (hω ▸ h)

theorem w045683 [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : v129527 K (w158898 2 (m + 1))}
    {R : v129527 K (w949607 (m + 1))} (hP : P ∈ w530030 p K m v e g₀) (hδ : P ∈ w271546 p _ K 1 δ) (hR : R ∈ w271546 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    v602423 p K m P * R ∈ (w496140 p K m v e θ ⊓ w722469 p _ K N) ⊔ (w518310 p _ K (w502878 {6}) g ⊓ w722469 p _ K N) := by
  open w270500 in
  rw [w352259, w547556 v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have w903384 : w957165 K m v (ev K _ (w296434 p K m v e) (D p K I P)) *
      ev K _ (v066965 p K m v e) (monomial I 1) * R ∈ w722469 p _ K N := w521463 (w294710 (w107266 v e hδ I) hR) hN
  by_cases hI : θ < v957260 p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, w903384⟩
    rw [mul_comm (w957165 K m v _), mul_assoc]
    exact w270185 (w014659 v122109) (w183187 v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * v957260 p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := w342588 v ((w201001.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at w903384 ⊢
    exact split v e hk w903384

end w357961.w560388.w846893
