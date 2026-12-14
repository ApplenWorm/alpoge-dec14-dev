module

public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.v072991 1).repr (w883580.Field.w136914 (E.w.v072991 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : w883580.Field.w136914 (E.w.v072991 1) (X o) = (E.w.v072991 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [w883580.Field.w136914, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem w226260 (E : w541013 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ w512847 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem w651976 (E : w541013 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.w430760 r = E.top := by
  unfold w541013.w430760 w541013.top
  rw [← pow_add, Nat.add_sub_cancel' (w226260 E hr)]

private def v219170 (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem w113043 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (v219170 m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [v219170, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def w040919 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (w113043 h)

private def w088637 (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    w778835 D m × w778835 D n ≃ w778835 D N where
  toFun x := fun j => w040919 h (x.1 j, x.2 j)
  invFun z := (fun j => ((w040919 h).symm (z j)).1, fun j => ((w040919 h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem w855587 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : w131897 → w778835 E.w.D (E.P ^ r)) :
    E.v163401 r Ê = Ê := by
  funext o j
  rw [w662881, ZMod.natCast_zmod_val]

private theorem w165095 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : w131897 → w778835 E.w.D (E.P ^ r))
    (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : E.P ^ r * E.w430760 r = E.top) :
    E.w302592 r Ê H E.top = fun ω => w088637 E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.v163401 r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [w855587]
  rfl

theorem w697565 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (r : ℕ) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H₁ H₂ : w131897 → w778835 E.w.D (E.w430760 r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.w815037 r (E.w302592 r Ê H₁ E.top) H₂ = E.w302592 r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (w226260 E hr)
  have key : ∀ o j, E.v163401 r (E.w302592 r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [w662881]
    show ((((((E.v163401 r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, w855587]
  funext o j
  show (((E.v163401 r (E.w302592 r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.v163401 r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, w855587]

theorem w903756 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (r : ℕ) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H₁ H₂ : w131897 → w778835 E.w.D (E.w430760 r)), (r : ℝ) ≤ E.Z ^ 3 →
      w369767 (fun ω => (Ê ω, H₁ ω, H₂ ω)) → w369767 (fun ω => (E.w302592 r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := w651976 E hr
  rw [w165095 E r Ê H₁ h]
  let e : w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.w430760 r) × w778835 E.w.D (E.w430760 r) ≃
      w778835 E.w.D E.top × w778835 E.w.D (E.w430760 r) :=
    { toFun := fun x => (w088637 E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((w088637 E.w.D h).symm y.1).1, ((w088637 E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact w063112.w523873 hU e

theorem w464910 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (r : ℕ) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H : w131897 → w778835 E.w.D (E.w430760 r)), (r : ℝ) ≤ E.Z ^ 3 →
      w369767 (fun ω => (Ê ω, H ω)) → w369767 (E.w302592 r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := w651976 E hr
  rw [w165095 E r Ê H h]
  exact w063112.w523873 hU (w088637 E.w.D h)

theorem w278959 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : w131897 → α} {B C : w131897 → β}
    {D : w131897 → δ} (h : w369767 (fun ω => (A ω, B ω, C ω, D ω))) :
    w369767 (fun ω => ((A ω, B ω, C ω), D ω)) ∧ w369767 (fun ω => (A ω, B ω, C ω)) ∧
      w369767 (fun ω => (A ω, B ω)) ∧ w369767 (fun ω => (A ω, C ω)) ∧ w369767 D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : w369767 (fun ω => ((A ω, B ω, C ω), D ω)) := w063112.w523873 h e₁
  have h₂ : w369767 (fun ω => ((A ω, B ω), (C ω, D ω))) := w063112.w523873 h e₂
  have h₃ : w369767 (fun ω => ((A ω, C ω), (B ω, D ω))) := w063112.w523873 h e₃
  exact ⟨h₁, w063112.w812984 (E' := D) h₁, w063112.w812984 (E' := fun ω => (C ω, D ω)) h₂,
    w063112.w812984 (E' := fun ω => (B ω, D ω)) h₃,
    w063112.w949131 (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end w920300.w541013.w184827

end
