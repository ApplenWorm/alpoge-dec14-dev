import P.M58596
import P.M15518
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w763171
open Matrix w581521.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (w295602 n ℝ)} {A : w427199 n ℝ} {y : w295602 n ℝ}
open scoped Matrix.Norms.Operator in
theorem w375358 (A : w427199 n ℝ) (y : w295602 n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem w647272 (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem w179394 : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (w375358 A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (w647272 h e k))
theorem w477719 {α : Matrix (Fin n') (Fin n) ℝ} {A' : w427199 n' ℝ} {y' : w295602 n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (w647272 h e k), i]
  refine ((w375358 A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using w375358 A' y'
end
variable {D : w063846} {x y Y : w295602 D.n ℝ} {U : w508236 D.n}
theorem w777968 {V : Submodule ℝ (w295602 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, w728383 D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := w915505 h
  rw [← w770728 h, (w062206 hp).1] at a
  obtain ⟨b, w841755, rfl⟩ := a
  replace m := (w841616 hp w841755 s hV).1 m
  obtain ⟨c⟩ := w240553 (w396750 hp) (w841755.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp w841755.1 c
  replace k : b = w357067 D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.v233583 hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := w597312 (w396750 hp) w841755.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.w335017, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, w434698 hp _, ((w392670 w841755).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.w335017, mulVec_mulVec, ← cm, ← mulVec_mulVec, w605519]
    exact c.w006465 (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem w088957 (h : D.w496948 U y) (m : Y ∈ w398963 U) : ad D.L ℝ Y *ᵥ y ∈ w398963 U := by
  rw [w605519]; exact neg_mem (w922871 h.2.2 Y m)
theorem w320161 (h : D.w496948 U y) (m : Y ∈ w398963 U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.v460018 U y :=
  ⟨w421469 Y h.1, w179394 (w383338 h.2.1 Y m) (w088957 h m)⟩
theorem w564908 : w903891 := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := w777968 h.1 (w383338 h.2.1) (w922871 h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ w320161 h a⟩
theorem w904596 {n n' : ℕ} {U : w508236 n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ w729349 x = B *ᵥ w729349 x) :
    ∀ x ∈ w398963 U, A *ᵥ x = B *ᵥ x := (w934931 (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem w966180 : w244553 := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (w564908 D U y h.1 x).1 m
  rw [w477719 (A' := ad D'.L ℝ (w343542 α *ᵥ Y)) (y' := y₁) (w383338 h.1.2.1 Y a) (w088957 h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact w421469 _ h₁
  · rw [w605519, w605519 (w343542 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (w904596 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, w506176, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine w904596 (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, w605519, w605519 (w343542 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (w904596 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, w412362, w506176, w506176, w506176, w412362, (r z c).1 w d]

end w581521.w234091.w763171
