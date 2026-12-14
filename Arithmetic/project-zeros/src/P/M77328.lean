module

public import P.M70871
public import P.M77563
public import P.M91282

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w077250 {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : w131897 → (α : σ) → w778835 D (q α)} {X' : w131897 → (α : σ) → w778835 D (q' α)} (hU : w369767 (v908891 Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ w223361 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (w223361 α)) (_ : ∀ α, DecidableEq (w223361 α)) (_ : ∀ α, Nonempty (w223361 α))
      (dec : (α : σ) → w778835 D m × Θ α → w778835 D (q α)) (w952105 : (α : σ) → w778835 D m × w223361 α → w778835 D (q' α))
      (F F' : w131897 → σ → w778835 D m) (Q : w131897 → (α : σ) → Θ α) (Q' : w131897 → (α : σ) → w223361 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (w952105 α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((w952105 α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        w369767 (v908891 (v908891 F Q) (v908891 F' Q')) ∧
        (∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let w770129 : σ × D → ℕ := fun k => q k.1
  let w168899 : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (w770129 k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (w168899 k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let w101007 : w131897 → (k : σ × D) → ZMod (w770129 k) := fun o k => Z o k.1 k.2
  let w946805 : w131897 → (k : σ × D) → ZMod (w168899 k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → w778835 D (q α)) × ((α : σ) → w778835 D (q' α))) ≃
      (((k : σ × D) → ZMod (w770129 k)) × ((k : σ × D) → ZMod (w168899 k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : w369767 (v908891 w101007 w946805) := by
    convert w063112.w523873 hU e using 1
  obtain ⟨w128585, w124562, w553413, w036043, w133356, w179284, w636690⟩ :=
    v265048.w781077 (σ := σ × D) (q := w770129) (q' := w168899) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let w685942 : ∀ {N : ℕ}, w778835 D m × (D → Fin (N / m)) → w778835 D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have w107972 : ∀ {N : ℕ} (p : w778835 D m × (D → Fin (N / m))) (j : D),
      (w685942 p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have w418967 : ∀ {N : ℕ} (p : w778835 D m × (D → Fin (N / m))) (j : D),
      (((w685942 p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [w107972]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (w685942 (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← w107972 p j, ← w107972 p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have w245098 : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have w157548 : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [w245098 j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (w245098 j)) (funext fun j => Fin.ext (w157548 j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → w131897 → Prop), v780494 (fun o => ∃ j, A j o) ≤ ∑ j, v780494 (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show w682678.real {o | ∃ j, A j o} ≤ ∑ j, w682678.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have w721131 : ∀ {N : ℕ} [NeZero N] (z : w778835 D N) (p : w778835 D m × (D → Fin (N / m))),
      z ≠ w685942 p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p w713276
    by_contra hc
    push Not at hc
    apply w713276
    funext j
    have h1 : (z j).val = (w685942 p j).val := by
      rw [w107972]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (w770129 k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (w168899 k / m)))) ≃
      (((σ → w778835 D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → w778835 D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => w685942, fun α => w685942,
    fun o α j => w128585 o (α, j), fun o α j => w124562 o (α, j), fun o α j => w553413 o (α, j),
    fun o α j => w036043 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => w418967 (e, θ) j,
    fun α e θ j => w418967 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert w063112.w523873 w133356 e2 using 1
  · refine (measureReal_mono fun o ho => w721131 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact w179284 (α, j)
  · refine (measureReal_mono fun o ho => w721131 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact w636690 (α, j)

theorem w712252 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q : ℕ} (x : w778835 w.D q)
    (e : w778835 w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.w293067 P n (τ' • w883580.Field.w136914 (w.v072991 1) x) =
      w099053 (w.v072991 1) (fun τ'' => (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [w099053, w883580.Field.w136914, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end w920300.v493898
