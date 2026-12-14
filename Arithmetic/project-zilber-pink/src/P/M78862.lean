module
public import P.M30483
public import P.M19182
public import P.M90820
public import P.M89008

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w564933
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w632481 {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q : ℕ} [NeZero q]
    (w158248 : (P : ℕ) ^ n ≤ q) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.w623945 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : w778835 w.D q ≃ (Unit → w778835 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : w369767 fun o (_ : Unit) => X o := w357961.w080701.w063112.w523873 hX e1
  have w622550 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (w357961.w080701.w063112.w656511 Z)
  obtain ⟨F, w398590, w133356, w418712, hpr⟩ := w689256 (σ := Unit) (m := m) (fun _ => w.v072991 1)
    (q := fun _ => q) (X := fun _ => X) hX1 w512847 w622550 (fun _ => w158248)
  let e2 : (Unit → w778835 w.D m × (w.D → Fin (q / m))) ≃
      (Unit → w778835 w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w392273 := w357961.w080701.w063112.w523873 w133356 e2
  have hF : w369767 fun o (u : Unit) => F u o :=
    w357961.w080701.w063112.w812984 (E' := fun o (u : Unit) => w398590 u o) w392273
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  refine ⟨fun i o => w099053 (w.v072991 1) w528699 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert w323099 (w.v072991 1) w528699 hb hF
  · have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.w293067 P n (τ' • a) = w528699 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, w136914 (w.v072991 1) (X o) =
        w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j →
        w099053 (w.v072991 1) w528699 (F α o) τ' = w.w293067 P n (τ' • w.w623945 1 X o) := by
      intro o ho
      rw [hg, w178017.w623945, ho, map_add, map_zsmul, w108667]
      simp only [w099053, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc v780494 (fun o => w099053 (w.v072991 1) w528699 (F α o) τ' ≠ w.w293067 P n (τ' • w.w623945 1 X o))
        ≤ v780494 (fun o => w136914 (w.v072991 1) (X o) ≠
            w136914 (w.v072991 1) (F α o) + (m : ℤ) • ∑ j, ((w398590 α o j : ℕ) : ℤ) • w.v072991 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono w418712 (fun ω ω' h => ?_) (w357961.w080701.w063112.w656511 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end w883580.Field.v690086.w564933
