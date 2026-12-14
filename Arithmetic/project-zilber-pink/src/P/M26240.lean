import P.M34871
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w063846
open L (w283727 w619373 w533388)
open w933418 (w940399 v159054 v083616 w277309)
variable {D : w063846} {d d' M n : ℕ} {α β : w427199 D.n ℚ}
theorem w418333 (A B : w427199 n ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w354353 (α β : w427199 D.n ℚ) (y : w295602 D.n ℝ) : v159054 (D' := D) (α * β) y = v159054 (D := D) α (v159054 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem w221738 (y : w295602 D.n ℝ) : v159054 (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem w616951 : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (w221738 y)).mpr hy⟩
theorem w110854 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (w354353 α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem w912447 {α : w427199 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, w277309 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem w991203 : w940399 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, w277309 A = (d : ℚ) • α) ∧
    ∃ A, w277309 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨w912447.2 h4 i j, w912447.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, w912447.1 fun i j => (h4 i j).1, w912447.1 fun i j => (h4 j i).2⟩
theorem w518282 (h : w940399 D D d α) : α * α⁻¹ = 1 := (w991203.1 h).2.1
theorem w840396 (h : w940399 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (w518282 h)
theorem w991288 (h : w940399 D D d α) : w940399 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w991203.1 h
  exact ⟨h0, h3, _, h2, h1, w840396 h, fun i j => ⟨w912447.2 h5 i j, w912447.2 h4 j i⟩⟩
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := w991203.1 h
  obtain ⟨w586492, g1, g2, w731638, ⟨A', w969539⟩, B', w120277⟩ := w991203.1 h'
  rw [w991203, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 w586492, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], w110854 h2 g2, w110854 w731638 h3,
    ⟨A * A', by rw [w418333, h4, w969539, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [w418333, h5, w120277, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem w089934 (h : 0 < d) : w940399 D D d 1 := ⟨h, w616951, 1, w616951, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem w257436 {γ : w473129 D.n} : γ ∈ D.w499190 M ↔ w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1 := (L.w229411 D M).1 γ
theorem w697218 (γ δ : w473129 n) : w277309 (γ * δ).1 = w277309 γ.1 * w277309 δ.1 := w283727 γ δ
theorem w002485 (γ : w473129 n) : (w277309 γ.1)⁻¹ = w277309 γ⁻¹.1 := inv_eq_right_inv (w619373 γ).1
theorem w149260 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v159054 (w277309 γ.1) y = v089970 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w743427 (γ : w473129 n) : v083616 (w277309 γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w728465 (α β : w427199 n ℚ) : v083616 (α * β) = v083616 α * v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem w316940 {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w940399 D D 1 (w277309 γ.1) := by
  have k : ∀ γ ∈ D.w499190 M, D.Hom D (w277309 γ.1) := fun γ h => ((L.w229411 D M).2 γ (w257436.1 h).1).2.2
  rw [w991203, w002485, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (w619373 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem w912113 {M' : ℕ} (h : M ∣ M') : D.w499190 M' ≤ D.w499190 M := fun _ u =>
  w257436.2 ⟨(w257436.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((w257436.1 u).2 i j)⟩
theorem w096662 : Function.Injective (w277309 : w427199 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem w086039 : w277309 (1 : w427199 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem w329596 (h : w940399 D D d α) {A B : w427199 D.n ℤ} (e : w277309 A = α) (e' : w277309 B = α⁻¹) : ∃ γ, w323984 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 h
  have i : A * B = 1 := w096662 (by rw [w418333, e, e', h1, w086039])
  let γ : w473129 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, v089970 γ y = v159054 α y := fun y => e ▸ (w149260 γ y).symm
  have z : ∀ x, w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := fun x => by
    ext i j; simp [w277309, ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => w096662 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((w354353 _ _ y).symm.trans (by rw [h1, w221738]))⟩⟩, rfl⟩
  rw [w418333, w418333, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem w994164 (h : w940399 D D d α) {δ : w473129 D.n} (u : δ ∈ D.w499190 (M * d ^ 2)) : ∃ γ ∈ D.w499190 M, w277309 γ.1 = α⁻¹ * w277309 δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := w991203.1 h
  have k : ∀ δ ∈ D.w499190 (M * d ^ 2), ∃ Z : w427199 D.n ℤ, w277309 (1 + (M : ℤ) • Z) = α⁻¹ * w277309 δ.1 * α := fun δ u => by
    choose Z w512847 using (w257436.1 u).2
    have e : w277309 δ.1 = 1 + ((M : ℚ) * d ^ 2) • w277309 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
      rw [← w086039]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, w277309, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, w840396 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (w277309 B * w277309 (of Z) * w277309 A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := w329596 (w138600 (w138600 (w991288 h) (w316940 u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, w002485, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, w257436.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg w277309 g2).trans e⟩

theorem w150567 : w940399 D D 1 1 := w089934 one_pos
theorem w711136 (h : w940399 D D d α) {y : w295602 D.n ℝ} (m : y ∈ D.X) : v159054 α y ∈ D.X := h.2.1.2 y m
theorem w893910 {γ : w473129 D.n} (h : γ ∈ D.w499190 M) {y : w295602 D.n ℝ} (m : y ∈ D.X) : v089970 γ y ∈ D.X := w149260 γ y ▸ w711136 (w316940 h) m
theorem w963817 (γ δ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (γ * δ) y = v089970 γ (v089970 δ y) := by rw [← w149260, ← w149260, ← w149260, w697218, w354353]
theorem v834731 (y : w295602 D.n ℝ) : v089970 1 y = y := by rw [← w149260, Units.val_one, w086039, w221738]
theorem w167493 (h : w940399 D D d α) {δ : w473129 D.n} (u : δ ∈ D.w499190 (M * d ^ 2)) : ∃ γ ∈ D.w499190 M, α * w277309 δ.1 = w277309 γ.1 * α := by
  obtain ⟨γ, m, e⟩ := w994164 (w991288 h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (w518282 h), mul_assoc, w840396 h, mul_one]⟩
section
variable {A B E : w427199 n ℤ}
theorem w608540 : w217210 M A A := fun _ _ => by simp
theorem w125699 (h : w217210 M A B) : w217210 M B A := fun i j => by simpa using (h i j).neg_right
theorem w917721 (h : w217210 M A B) (h' : w217210 M B E) : w217210 M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem w825642 {M' : ℕ} (l : M' ∣ M) (h : w217210 M A B) : w217210 M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem w204442 {A' B' : w427199 n ℤ} (h : w217210 M A B) (h' : w217210 M A' B') : w217210 M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.v410370} {σ : ℂ ≃+* ℂ} {y y' : w295602 D.n ℝ} {u : ℕ → w427199 D.n ℤ}
theorem w291326 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) (m : y ∈ D.X) : C.w180751 (.refl ℂ) y (v089970 γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => w608540⟩
theorem v539314 (h : C.w180751 σ y y' u) {γ : w473129 D.n} (m : γ ∈ D.w499190 3) : C.w180751 σ y (v089970 γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (w291326 m (C.wf _ _ _ _ h).2.1)
theorem w825972 {γ : w473129 D.n} (h : C.w180751 σ (v089970 γ y) y' u) (m : γ ∈ D.w499190 3) (k : y ∈ D.X) : C.w180751 σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (w291326 m k) h
theorem w355095 {y'' u'} (h : C.w180751 σ y y' u) (h' : C.w180751 σ y y'' u') :
    ∃ γ ∈ D.w499190 3, y'' = v089970 γ y' ∧ ∀ N, 0 < N → w217210 N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => w917721 (by simpa only [mul_one, mul_assoc] using w204442 (w608540 (A := u' N)) (w125699 (b N n)))
    (w204442 (c N n) w608540)⟩
theorem w178232 (h : C.w180751 σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : w295602 D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.w180751 σ x x' w ∧ w217210 M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem w668018 (h : C.w180751 σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : w217210 M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end w581521.w167885
