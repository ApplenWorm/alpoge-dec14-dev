module

public import P.M46990

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w903466 w080701 Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section w369767
variable {R : Type} [CommRing R] [Fintype R] {E : σ → w131897 → R}

theorem w440379 (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    w369767 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne w713276.symm]
      right_inv := fun y => by simp [update_of_ne w713276.symm] }
  convert hE.comp (w546029 e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : w131897 → R) => Z ω) E α _ δ

theorem w644385 (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ) : w369767 fun ω => (E α ω, E γ ω) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne w713276.symm]⟩)
end w369767

section w200342
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem v768555 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * w342176 β = w342176 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem w950199 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (w342176 χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [w342176, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem w264684 {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have w631263 : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 w631263).pow_left)
  simpa using this
end w200342

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → w131897 → ZMod (p ^ n)}

def w023032 (E : σ → w131897 → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : w131897) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def v532100 (E : σ → w131897 → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → w131897 → ZMod (p ^ n) :=
  update E α (w023032 E α γ s)
def v629579 (E : σ → w131897 → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → w131897 → ZMod (p ^ n) :=
  update (v532100 E α γ s) γ (w023032 E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem w449207 (s : ZMod p) : v532100 E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem w991149 (w713276 : α ≠ γ) (s t : ZMod p) : v629579 E α γ s t = update (v532100 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * v532100 E α γ s γ ω + 1 * v532100 E α γ s α ω := by
  rw [v629579]
  congr 1
  funext ω
  simp only [v532100, w023032, update_self, update_of_ne w713276.symm]
  ring

theorem w269707 (w713276 : α ≠ γ) (s t : ZMod p) : v629579 E α γ t s ∘ Equiv.swap α γ = v629579 E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [v629579, v532100, update_of_ne w713276]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [v629579, v532100, update_of_ne w713276]
  · simp [v629579, v532100, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ)
include hE w713276

omit [Fact p.Prime] in
theorem w418397 (s : ZMod p) : w369767 fun ω δ => v532100 E α γ s δ ω :=
  w449207 (E := E) s ▸ w440379 hE w713276 isUnit_one _

theorem w782082 {s t : ZMod p} (h : s ≠ t) : w369767 fun ω δ => v629579 E α γ s t δ ω :=
  w991149 (E := E) w713276 s t ▸ w440379 (w418397 hE w713276 s) w713276.symm (w264684 h) _

variable {W : w080701.w630197 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem w472396 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, w499190 (fun j => w (α, l, j)) m ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.w381272 E w α γ β χ 0 w713276 hE h

theorem w949576 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, w499190 (fun j => w (α, l, j)) (m + 1) ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (v532100 E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.w381272 (v532100 E α γ s) w α γ β χ' 1 w713276 (w418397 hE w713276 s) h, v532100, update_idem]
  congr 2
  funext ω
  simp only [hs, w023032, update_self, update_of_ne w713276.symm, Fin.val_one, pow_one]
  ring

theorem w260895 (s : ZMod p) (h : ∀ l m, w499190 (fun j => w (α, l, j)) m ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (v532100 E α γ s) w = 𝒥.comb E w := by
  rw [w449207, w472396 hE w713276 𝒥 isUnit_one _ h]

theorem w249588 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m) :
    𝒥.comb (v532100 E α γ s) w = 𝒥.comb (v629579 E α γ s t) w := by
  rw [w991149 w713276, w472396 (w418397 hE w713276 s) w713276.symm 𝒥 (w264684 hst) _ h]

theorem w075341 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m) :
    𝒥.comb (v532100 E α γ t) w = 𝒥.comb (v629579 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [w249588 hE w713276 𝒥 hst.symm h, ← w269707 w713276 s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (w782082 hE w713276 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end w357961.w075803.w550942
