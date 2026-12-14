module

public import P.M22798
public import P.M30483
public import P.M19182
public import P.M90820
public import P.M89008
public import P.M72875
public import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w083122
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w145387 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (w158248 : (P : ℕ) ^ n ≤ q) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ]
    {Z : w131897 → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.w623945 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : w778835 w.D q ≃ (Unit → w778835 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : w369767 fun o (_ : Unit) => X o := w357961.w080701.w063112.w523873 hX e1
  have w019127 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have w605543 : Indep (fun o (_ : Unit) => X o) (fun _ : w131897 => ()) := w357961.w080701.v724198.w873154 hX1.1
  obtain ⟨F, w398590, w133356, -, hpr⟩ := w689256 (σ := Unit) (m := m) (fun _ => w.v072991 1)
    (q := fun _ => q) (X := fun _ => X) hX1 w019127 w605543 (fun _ => w158248)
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
  have w076856 : w369767 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => w099053 (w.v072991 1) w528699 (F i.1 o) i.2 :=
    w323099 (w.v072991 1) w528699 hb hF
  have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.w293067 P n (τ' • a) = w528699 τ' a := fun τ' a => by rw [hrd]; rfl
  let V : w131897 → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.w293067 P n (i.2 • w136914 (w.v072991 1) (X o))
  have hV : w704569 V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.w293067 P n (i.2 • w136914 (w.v072991 1) x)) h
  obtain ⟨E, w904687, w167591, w455779⟩ := w357961.w080701.w181844.w477446 hXZ hV w076856
  have key : ∀ o, w136914 (w.v072991 1) (X o) =
      w136914 (w.v072991 1) (F () o) + (m : ℤ) • ∑ j, ((w398590 () o j : ℕ) : ℤ) • w.v072991 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => w099053 (w.v072991 1) w528699 (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show w099053 (w.v072991 1) w528699 (F () o) τ' = w.w293067 P n (τ' • w136914 (w.v072991 1) (X o))
    rw [hg, ho, map_add, map_zsmul, w108667]
    simp only [w099053, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : v780494 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => w099053 (w.v072991 1) w528699 (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc v780494 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => w099053 (w.v072991 1) w528699 (F i.1 o) i.2) ≠ V o)
        ≤ v780494 (fun o => w136914 (w.v072991 1) (X o) ≠
            w136914 (w.v072991 1) (F () o) + (m : ℤ) • ∑ j, ((w398590 () o j : ℕ) : ℤ) • w.v072991 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert w904687, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc v780494 (fun o => E o ((), τ') ≠ w.w293067 P n (τ' • w.w623945 1 X o))
        ≤ v780494 (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := w455779
      _ ≤ _ := h0
  · exact w167591.mono (fun ω ω' h => congrArg Prod.fst h) (w357961.w080701.w063112.w656511 Z)

end w920300.v476373.w083122
