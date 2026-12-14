import P.M43568
set_option autoImplicit false

noncomputable section
namespace w581521.R
open Matrix w581521.L
open w810138 (w163463 w654877)
open scoped Kronecker
variable {n : ℕ} {L : w148367 n} {y z : w295602 n ℝ}

theorem v040221 (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (w133764 : w800042) : w883958 := fun D => by
  obtain ⟨c, hc, H⟩ := w410811 w293067 w079641 D.n
  choose P χ w using fun y : D.X => H _ (v286093.w716345 y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * w139207 D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → w954675 D.L (P a * (P b)⁻¹).1 := fun a b e => w174673.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => w883293 (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z w617143 w020316 w209388 using fun y => w133764 _ _ _ D.mem _ ((h1 y).w715738 (w619373 _).1 D.mem)
  have w574720 := fun y => (w209388 y).symm ▸ w421469 (Y y) (mem_connectedComponentIn (w617143 y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((w919301 w624511 w407511 D hc).prod ((w039743 D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨w617143 y, w020316 y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, w694113⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (w619373 (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : w656176 ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := w554838 (h1 x) (w619373 _).1 D.mem (w574720 x) (e2 ▸ w574720 ⟨y, hy⟩)
    rwa [mulVec_mulVec, w163463, ← w283727, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have w109143 : w323984 D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => w407083 (w883293 a) i D.mem m h) fun v h =>
      ⟨_, w554838 (w883293 a) i D.mem m h, by rw [v089970, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨w109143, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    v286093.w688049 w109143 hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun w694113 p) k).symm) _
  · have e : w656176 ℝ (P x) = w656176 ℝ (P x * (P ⟨y, hy⟩)⁻¹) * w656176 ℝ (P ⟨y, hy⟩) := by rw [← w283727, inv_mul_cancel_right]
    have k := (w883293 a).w825663 i
    have t := (w883293 a).w178655 (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (w656176 ℝ (P x))ᵀ * -(w825663 D.L ℝ * w178655 D.L (w163463 _ *ᵥ y)) * w656176 ℝ (P x) = (w656176 ℝ _)ᵀ * -(w825663 D.L ℝ * w178655 D.L y) * w656176 ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, w163463]
    rw [← mul_assoc (w656176 ℝ _⁻¹), (w619373 _).2, one_mul]

end w581521.R
