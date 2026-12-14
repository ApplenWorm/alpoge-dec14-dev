module

public import P.M64399

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803.w550942
open _root_.w357961 _root_.w357961.w075803
open w903466 w080701 Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section w369767
variable {R : Type} [CommRing R] [Fintype R] {E : σ → w131897 → R}

theorem w440379 (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    w369767 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have w695666 : γ ≠ α := w713276.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, w695666]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, w695666] }
  convert hE.comp (w546029 sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem w644385 (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ) : w369767 fun ω => (E α ω, E γ ω) := by
  exact hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [w713276.symm])⟩)
end w369767

section w200342
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem v768555 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * w342176 β = w342176 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold w342176 at h
  have w245098 : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 w245098)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem w950199 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (w342176 χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [w342176, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem w264684 {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have w631263 : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 w631263).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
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
  unfold v532100 w023032
  simp only [one_mul]

theorem w991149 (w713276 : α ≠ γ) (s t : ZMod p) : v629579 E α γ s t = update (v532100 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * v532100 E α γ s γ ω + 1 * v532100 E α γ s α ω := by
  unfold v629579; congr 1; ext ω
  simp only [v532100, w023032, update_self, update_of_ne w713276.symm]
  ring

theorem w269707 (w713276 : α ≠ γ) (s t : ZMod p) : v629579 E α γ t s ∘ Equiv.swap α γ = v629579 E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [v629579, v532100, update_of_ne w713276]
  by_cases hγ : δ = γ
  · subst hγ; simp [v629579, v532100, update_of_ne w713276]
  simp [v629579, v532100, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ)
include hE w713276

omit [Fact p.Prime] in
theorem w418397 (s : ZMod p) : w369767 fun ω δ => v532100 E α γ s δ ω := by
  rw [w449207 (E := E) s]; exact w440379 hE w713276 isUnit_one _

theorem w782082 {s t : ZMod p} (h : s ≠ t) : w369767 fun ω δ => v629579 E α γ s t δ ω := by
  rw [w991149 (E := E) w713276 s t]; exact w440379 (w418397 hE w713276 s) w713276.symm (w264684 h) _

variable {W : w080701.w630197 p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem w472396 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, w499190 (fun j => w (α, l, j)) m ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.w381272 E w α γ u χ 0 w713276 hE h

theorem w949576 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, w499190 (fun j => w (α, l, j)) (m + 1) ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (v532100 E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.w381272 (v532100 E α γ s) w α γ u χ' 1 w713276 (w418397 hE w713276 s) h
  rw [← key, v532100, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [w023032, update_self, update_of_ne w713276.symm, Fin.val_one, pow_one]; ring

theorem w260895 (s : ZMod p) (h : ∀ l m, w499190 (fun j => w (α, l, j)) m ≤ w499190 (fun j => w (γ, l, j)) m) :
    𝒥.comb (v532100 E α γ s) w = 𝒥.comb E w := by
  have := w472396 hE w713276 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← w449207] at this

theorem w249588 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m) :
    𝒥.comb (v532100 E α γ s) w = 𝒥.comb (v629579 E α γ s t) w := by
  rw [w991149 w713276]; exact (w472396 (w418397 hE w713276 s) w713276.symm 𝒥 (w264684 hst) 1 h).symm

theorem w075341 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, w499190 (fun j => w (γ, l, j)) m ≤ w499190 (fun j => w (α, l, j)) m) :
    𝒥.comb (v532100 E α γ t) w = 𝒥.comb (v629579 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (w782082 hE w713276 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [w249588 hE w713276 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [w269707 w713276 s t]

end w357961.w534253.w357961.w075803.w550942
