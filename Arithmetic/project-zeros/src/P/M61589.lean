module

public import P.M45825
public import P.M20150

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w368499

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w103432 (E : w541013 L) {ι κ : Type} (w683382 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (k₁ : κ) : w131897 → w778835 E.w.D (E.P ^ r) :=
  fun o => E.v163401 r (w698149 (w683382 k₁)) o + E.v163401 r (E.w377375 w683382 X w698149 k₁) o

def w521362 (E : w541013 L) {ι κ : Type} (w683382 : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (k₁ : κ) :
    w131897 → (κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.w377375 w683382 X w698149 k o, fun b => E.v163401 r (w698149 b.1) o)

theorem w185648 (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w683382 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (w568087 : ℕ) (hF : E.w820842 w568087 w683382 m q q' X w698149) (r : ℕ)
    (hr : E.P ^ r ∣ q') (w449104 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    w369767 (v908891 (w103432 E w683382 r X w698149 k₁) (w521362 E w683382 r X w698149 k₁)) ∧
      v780494 (fun o => E.v163401 r (X k₁) o ≠ w103432 E w683382 r X w698149 k₁ o) ≤ E.sc.τ / 32 ∧
      w851296 E.w.W (v908891 (w103432 E w683382 r X w698149 k₁) (w521362 E w683382 r X w698149 k₁)) = E.w343060 w683382 (E.P ^ r) X w698149 ∧
      Loc (E.v163401 r (X k₁)) ∧
      Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (w568087 + 4) := by
  classical
  have hV := w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF
  set b₀ := w683382 k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : w778835 E.w.D n) (j : E.w.D),
      w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.v072991 1).repr (w883580.Field.w136914 (E.w.v072991 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [w883580.Field.w136914, Module.Basis.repr_sum_self]
  let φ : w778835 E.w.D q' →+ w778835 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : w778835 E.w.D q', w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have w963968 : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → w778835 E.w.D q') × (κ → w778835 E.w.D q) →+
      w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ b₀} → w778835 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (z.1 b₀)),
        (z.2, fun b => w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have w800729 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv w963968
    let w698452 : ι → w778835 E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(w698452, a), ?_⟩
    show (w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (w698452 b₀)),
        (a, fun b => w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (w698452 b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (w698452 b₀)) = e
      rw [hφ]
      simp only [w698452, dif_pos rfl]
      exact Function.surjInv_eq w963968 e
    · funext b
      show w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (w698452 b.1)) = w b
      rw [hφ]
      simp only [w698452, dif_neg b.2]
      exact Function.surjInv_eq w963968 _
  let c : (κ → w778835 E.w.D q) → w778835 E.w.D (E.P ^ r) := fun a =>
    w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) (a k₁))
  let g2 : w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ b₀} → w778835 E.w.D (E.P ^ r))) ≃
      w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ b₀} → w778835 E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have w721042 := w369767.comp hV.1 (w904530 h w800729)
  have w315701 := w523873 w721042 g2
  have w286148 : v908891 (w103432 E w683382 r X w698149 k₁) (w521362 E w683382 r X w698149 k₁) =
      fun o => g2 (h ((fun b => w698149 b o), fun k => E.w377375 w683382 X w698149 k o)) := rfl
  have w123109 : w369767 (X k₁) := (w834876.1 (w812984 hF.2.2.1)).1 k₁
  have w011886 : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (w778835 E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have w013688 : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have w491591 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have w019127 : 0 < E.Z := by linarith [E.w472339]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.w982104)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos w019127).trans (by linarith)
  have w370334 : Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [w011886, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul w449104 w491591 (mul_nonneg (Nat.cast_nonneg _) w013688)
          (pow_nonneg (by linarith [E.w472339]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [w286148]; exact w315701, (hV.2 k₁).2.2 r, ?_, w123109.1.comp (fun x => w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) x)), w370334, ?_⟩
  ·
    unfold w541013.w343060
    apply w715882
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.v163401 r (w698149 b₀) o = E.v163401 r (w698149 b₀) o' := congrFun hb b₀
        have h2 : E.v163401 r (E.w377375 w683382 X w698149 k₁) o = E.v163401 r (E.w377375 w683382 X w698149 k₁) o' :=
          congrArg (fun z => w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) z)) (congrFun ha k₁)
        show E.v163401 r (w698149 b₀) o + E.v163401 r (E.w377375 w683382 X w698149 k₁) o =
          E.v163401 r (w698149 b₀) o' + E.v163401 r (E.w377375 w683382 X w698149 k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.v163401 r (E.w377375 w683382 X w698149 k₁) o = E.v163401 r (E.w377375 w683382 X w698149 k₁) o' :=
          congrArg (fun z => w883580.Field.w909024 (E.w.v072991 1) (E.P ^ r) (w883580.Field.w136914 (E.w.v072991 1) z)) (congrFun hA k₁)
        have w745764 : E.v163401 r (w698149 b₀) o + E.v163401 r (E.w377375 w683382 X w698149 k₁) o =
            E.v163401 r (w698149 b₀) o' + E.v163401 r (E.w377375 w683382 X w698149 k₁) o' := hE
        rw [h2] at w745764
        exact add_right_cancel w745764
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := w778835 E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := w778835 E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (w778835 E.w.D q)) ≤ E.Z ^ w568087 := by
      rw [w011886]
      have := hF.2.2.2.2.2.1
      unfold w541013.w874025 at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ w568087 :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) ≤
        E.Z ^ (w568087 + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub w370334 (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ w568087 ≤ E.Z ^ (w568087 + 4) := pow_le_pow_right₀ w081952 (by omega)
    linarith

end w920300.w368499

end
