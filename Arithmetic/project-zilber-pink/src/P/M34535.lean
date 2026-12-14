import P.M34195
import P.M26240
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418
open L (w954675 w084195)
namespace w778853
variable {D : w063846} {d M n : ℕ} {α β : w427199 D.n ℚ}
theorem w736449 {A B : w427199 n ℤ} : w217210 M A B ↔ ∃ X : w427199 n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem w284023 (e : ℕ) (A : w427199 n ℤ) : w277309 ((e : ℤ) • A) = (e : ℚ) • w277309 A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem w199386 (A B : w427199 n ℤ) : w277309 (A + B) = w277309 A + w277309 B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem v745273 {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem w728312 (h : w940399 D D d α) {A : w427199 D.n ℤ} (e : w277309 A = α) (c : w217210 M A 1) : ∃ γ ∈ D.w499190 M, γ.1 = A := by
  have k := congrArg det (w954675.w825663 (L := D.L) h.2.1.1 (w518282 h))
  rw [det_mul, det_mul, det_transpose, ← e, show (w277309 A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (w084195 (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (w825663 D.L ℚ).det = 1 * (w825663 D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := w329596 h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← w418333, mul_nonsing_inv _ u, w086039])).symm
  exact ⟨γ, w257436.2 ⟨a, c⟩, rfl⟩
theorem v687809 (h' : w940399 D D d β) {A B W : w427199 D.n ℤ} (a : w277309 A = (d : ℚ) • α) (b : w277309 B = (d : ℚ) • β) (c : w217210 (M * d ^ 2) A (W * B)) :
    ∃ G, w277309 G = α * β⁻¹ ∧ w217210 M G W := by
  obtain ⟨B', b'⟩ := (w991203.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := w736449.1 c
  refine ⟨W + (M : ℤ) • (X * B'), v745273 (K := ℚ) h'.1 ?_, w736449.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, w199386, w199386, w284023, w284023, w418333, w418333, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, w518282 h', mul_one]
  congr 2
  push_cast
  ring
theorem v939934 (h : w940399 D D d α) : D.v463352 D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, w518282 h, w840396 h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end w778853
open w778853
theorem w777486 : w062823 := fun D => by
  refine ⟨fun M γ m => ⟨w316940 m, (w257436.1 m).2, w149260 γ, fun M' c => w257436.2 ⟨(w257436.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, w518282 h, w840396 h⟩, w991288 h, fun _ _ => w138600 h, fun _ _ => w167493 h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : w427199 D.n ℚ → w427199 D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : w427199 D.n ℚ → w427199 D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, w940399 D D d α → w277309 (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | w940399 D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : w940399 D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | w940399 D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | w940399 D D d α}) h
    obtain ⟨G, g, c⟩ := v687809 (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := w728312 (w138600 h (w991288 h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, w840396 h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ w825663 D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        w954675.w825663 (L := D.L) h.2.1.1 (w518282 h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := w729349 c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ w729349 c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show w729349 c ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 c =
        ((c ⬝ᵥ w825663 D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [w825663, w729349, mulVec, dotProduct], e] at p
    simp at p
end w581521.w167885
