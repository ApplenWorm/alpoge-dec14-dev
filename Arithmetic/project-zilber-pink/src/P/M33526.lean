module

public import P.M56310

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

theorem w361564 : v122109.Nonempty := ⟨0, by simp [v122109]⟩

theorem w034782 {A : Type} [IntCast A] {q : w667447 (w300491 A) → Prop}
    (hq : ∀ x : w667447 (w300491 ℤ), x.v364617 → q (x.map fun z l => (z l : A)))
    {x : w689164 (w667447 (w300491 ℤ))} (hx : x.v783589 w667447.v364617) : (up A x).v783589 q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace w016332
variable {k : w016332}

theorem w244226.w282656 (hk : k.w244226) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [w016332.τ, hk.w230125.1, one_half_pos.trans hk.w683657.1]

theorem w244226.w724751 (hk : k.w244226) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem w640724 {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (w667447.c w649723 θ : w667447 V).v364617 := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [w649723]⟩, hθ⟩
  fin_cases l <;> simp [w649723]

theorem w244226.w543377 (hk : k.w244226) {V : Type} : (k.h : w689164 (w667447 V)).v783589 w667447.v364617 :=
  w640724 hk.θ.le

theorem w715618 {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).v783589 w667447.v364617 :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem w244226.w191703 (hk : k.w244226) (v : Fin 3) (e : ℕ) : (k.a v e).v783589 w667447.v364617 := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [w016332.a, w689164.w103885, List.mem_map]
  exact ⟨⟨w361564, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨w361564, h5⟩⟩

theorem w244226.w948675 (hk : k.w244226) (v : Fin 3) : (k.d v).v783589 w667447.v364617 := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [w016332.d, w689164.w103885, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem w445715 {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem w172577 {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem w244226.w547334 (hk : k.w244226) : k.k₁.v783589 w667447.v364617 := by
  rw [w016332.k₁, w689164.w103885]
  refine ⟨⟨hk.w543377, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.w230125.2, hk.w683657.2]
  · simpa [w₁] using hk.w683657.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.w191703 _ _, w715618 (by linarith [w445715 hq, hk.θ])⟩

theorem w244226.w435599 (hk : k.w244226) : k.k₂.v783589 w667447.v364617 := by
  rw [w016332.k₂, w689164.w103885]
  refine ⟨⟨hk.w543377, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.w230125.2, hk.w683657.2]
  · simpa [w₂] using hk.w683657.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.w547334, hk.w948675 v⟩, w715618 (by linarith [hk.w724751, hk.θ])⟩

theorem w244226.w016595 (hk : k.w244226) (R : w913560) {x : w689164 (w667447 (w300491 ℤ))}
    (hx : x.v783589 w667447.v364617) : (up v998482 x).v783589 fun y => y.v364617 ∧ y.w668408 R k.τ := by
  refine w034782 (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact w755063 R hk.w282656 _ | trivial⟩

end w016332

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem w445019 (h4 : (l : ℕ) < 4) : z₁ a b l = w733844 a b u u' l := by
  fin_cases l <;> simp_all [z₁, w733844]

theorem w893692 (h4 : (l : ℕ) < 4) : z₂ a b l = w011396 a b u l := by
  fin_cases l <;> simp_all [z₂, w011396]

theorem w918890 (hl : l ∈ v122109) (h4 : (l : ℕ) < 4) : w011396 a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [v122109, w011396, z₁]

end Points

theorem w895994 (i m : ℕ) (x : w689164 (w667447 (w300491 ℤ))) :
    (up v998482 x).map (w667447.map (v163401 i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ w689164.sup hx hy
  | inf x y hx hy => exact congrArg₂ w689164.inf hx hy

section w200342
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem w967131 : v163401 i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [v163401, z₂]

theorem w607108 (u u' : ℕ → ℕ) :
    v163401 i m (w733844 a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [v163401, w733844]

theorem w391730 (u : ℕ → ℕ) :
    v163401 i m (w011396 a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [v163401, w011396]

variable {a b} {c : ℕ → ℕ}

theorem w176843 (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (w573381 : ![a, b, c] v i = u i ^ e * u' i) :
    v163401 i m (w733844 a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [w573381]; push_cast; ring
  rw [w607108]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem w878177 (hc : a i + b i = c i) (v : Fin 3) :
    v163401 i m (w011396 a b (![a, b, c] v)) = w660062 v ![(a i : ZMod m), b i] := by
  rw [w391730]
  funext l
  fin_cases v <;> fin_cases l <;> simp [w660062, ← hc]

end w200342

end w357961.w560388
