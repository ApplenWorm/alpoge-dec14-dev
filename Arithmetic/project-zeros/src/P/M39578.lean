module

public import P.M98452
public import P.M98193
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w947418
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w855120 {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have w573381 := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have w291978 := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt w291978] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem w297568 {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem w086753 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : w131897 → w778835 w.D q} (hX : w369767 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
      (Q : w131897 → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → w778835 w.D q),
      Function.Injective dec ∧ w369767 (v908891 (fun o i => E i o) Q) ∧
        w.w356504 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.w623945 1 X) ∧
        v780494 (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with w358442
  let w247790 : Unit → w131897 → w778835 w.D q := fun _ => X
  have w815779 : w369767 fun o (α : Unit) => w247790 α o :=
    w357961.w080701.w063112.w523873 hX (Equiv.funUnique Unit (w778835 w.D q)).symm
  obtain ⟨F, Q', w133356, -, w373821⟩ := w689256 (m := m) (fun _ : Unit => w.v072991 1) (q := fun _ => q) w815779
    (Z := fun _ : w131897 => ()) (w357961.w080701.v724198.w307206 ()) (w357961.w080701.v724198.w873154 w815779.1)
    (fun _ => hm)
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  let w379601 := Equiv.ofBijective _ hb
  have hinv : ∀ x, w379601.symm (w099053 (w.v072991 1) w528699 x) = x := fun x => w379601.symm_apply_apply x
  let G : (Unit → w778835 w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => w099053 (w.v072991 1) w528699 (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (w379601.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (w379601.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have w286148 : w369767 (v908891 (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => w099053 (w.v072991 1) w528699 (F () o) i.2)
      fun o => Q' () o) :=
    w357961.w080701.w063112.w523873 w133356 G
  have w926297 : ∀ o, w136914 (w.v072991 1) (X o) = w136914 (w.v072991 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.v072991 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.v072991 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, w577046, w297568,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by
    unfold w178017.w293067
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => w099053 (w.v072991 1) w528699 (F () o) i.2, fun o => Q' () o,
    fun p j => (((w379601.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (w379601.symm fun τ => p₁.1 ((), τ)) j = (w379601.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => w855120 (congrFun h12 j)
    have h1 : (w379601.symm fun τ => p₁.1 ((), τ)) = w379601.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have w860464 := w379601.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun w860464 τ
  · convert w286148 using 1
  · convert w357961.w080701.w063112.w812984 w286148 using 1
  · have hsub : ∀ o, w099053 (w.v072991 1) w528699 (F () o) τ' ≠ w.w293067 P n (τ' • w.w623945 1 X o) →
        w136914 (w.v072991 1) (X o) ≠ w136914 (w.v072991 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.v072991 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.w834790 P hP n) (τ' • w136914 (w.v072991 1) (X o))
      rw [heq]
      change _ = w528699 τ' (w136914 (w.v072991 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.v072991 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [w108667]
      simp only [w099053, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (w373821 ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((w379601.symm fun τ => w099053 (w.v072991 1) w528699 (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        w136914 (w.v072991 1) (X o) ≠ w136914 (w.v072991 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.v072991 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := w926297 o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (w379601.symm fun τ => w099053 (w.v072991 1) w528699 (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (w373821 ())

end w920300.v476373.w947418
