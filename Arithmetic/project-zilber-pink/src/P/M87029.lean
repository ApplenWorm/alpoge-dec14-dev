import P.M70619
import P.M13423
import P.M99357

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846
variable {D D' E : w063846} {α : w892880 D'.n D.n ℚ} {U : w508236 D.n}

theorem w333495 (h : w949582 D D' α) (x : w295602 D.n ℝ) : w343542 α * ad D.L ℝ x = ad D'.L ℝ (w343542 α *ᵥ x) * w343542 α := by
  induction (w889875 : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [w506176, w691207, w691207, ← w932100, h, w932100]
  | zero => simp [w611040]
  | add x z _ _ a b => rw [mulVec_add, w512220, w512220, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul, a]
theorem w261550 (h : w949582 D D' α) (x x' : w295602 D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem w708713 (h : w949582 D D' α) (y : w295602 D.n ℝ) (x : w295602 D.n ℚ) :
    ad D'.L ℝ (w343542 α *ᵥ y) *ᵥ w729349 (α *ᵥ x) = w343542 α *ᵥ ad D.L ℝ y *ᵥ w729349 x := by
  rw [← w506176, mulVec_mulVec, ← w333495 h, mulVec_mulVec]
theorem w690136 (h : w949582 D D' α) {y : w295602 D.n ℝ} {x : w295602 D.n ℚ} (a : w776185 D y x) : w776185 D' (w343542 α *ᵥ y) (α *ᵥ x) := by
  rw [w776185, w708713 h, show _ *ᵥ w729349 x = 0 from a, mulVec_zero]
theorem w120012 {β : w892880 E.n D'.n ℚ} (h : w949582 D D' α) (h' : w949582 D' E β) : w949582 D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem w994220 {β : w892880 D.n D'.n ℚ} (h : w949582 D D' α) (i : α * β = 1) (i' : β * α = 1) : w949582 D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem w056064 (h : w949582 D D' α) (d : D.w107538 U = U) : D'.w107538 (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [w063846.w107538, w063846.w107538, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, w261550 h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, w261550 h x x'⟩
theorem w786551 {n n' : ℕ} {β : w892880 n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : w892880 n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : w494702 D} {T' : w494702 D'} {σ : ℂ ≃+* ℂ} {y y' : w295602 D.n ℝ} {y'' : w295602 D'.n ℝ} {u : ℕ → w427199 D.n ℤ} {v : ℕ → w427199 D'.n ℤ}
theorem w407580 (m : T.w180751 σ y y' u) {a : w295602 D.n ℚ} (h : ∀ x ∈ D.X, w776185 D x a) : w528174 u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := w404253 a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show w729349 ((d : ℚ) • a) = (d : ℝ) • w729349 a from funext fun i => by simp [w729349], mulVec_smul, show _ *ᵥ w729349 a = 0 from h x s,
    smul_zero]
theorem v537254 (m0 : v132643) (w095186 : w971240) (hx : w244553) (w779923 : w293095) (pa : Pair T T') (h : D.Hom D' α) (m : T.w180751 σ y y' u)
    (m' : T'.w180751 σ (w343542 α *ᵥ y) y'' v) (c : IsCompl U (D.w481399 U)) (c' : ∀ a, a ∈ D.w481399 U ↔ ∀ x ∈ D.X, w776185 D x a)
    (t : ∀ y ∈ D.X, D.v970510 U y ∧ y ∈ w398963 U ∧ ∀ V, D.v970510 V y → V ≤ U) (s : ∀ a ∈ D.w481399 U, ∃ b, w528174 v (α *ᵥ a) b) :
    ∃ β, w949582 D D' β ∧ β.rank = α.rank ∧ w502244 u v α β ∧ v743419 u U U ∧ (∀ x ∈ U, w776185 D' (y'' - w343542 β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = w343542 β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.w202300 σ u N x x' ∧ T'.w202300 σ v N (w343542 α *ᵥ x) (w343542 β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := w779923 D D' T T' σ U α y y' u (w343542 α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => w261550 h.1 x x', w708713 h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((w095186 D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨w407580 m ((c' a).1 p), s a p⟩
  obtain ⟨rk, w168457⟩ := (w095186 D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ w398963 U', w343542 β *ᵥ x = w343542 β₁ *ᵥ x := (w934931 (W := LinearMap.eqLocus (w343542 β).mulVecLin (w343542 β₁).mulVecLin)).2
    fun x p => show w343542 β *ᵥ w729349 x = w343542 β₁ *ᵥ w729349 x by rw [w506176, w506176, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.v460018 U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, w168457 h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [w776185, w550753, sub_mulVec, w708713 (w168457 h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.v460018 U' y', y'' + w343542 β *ᵥ (x - y') = w343542 β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨w168457 h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end w581521.w234091.v747052
