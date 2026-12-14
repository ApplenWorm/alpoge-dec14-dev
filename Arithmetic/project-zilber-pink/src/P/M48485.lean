import P.M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846
variable {D : w063846}

theorem w418333 {m n k : ℕ} (A : w892880 m n ℤ) (B : w892880 n k ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w096662 {m n : ℕ} {A B : w892880 m n ℤ} (h : w277309 A = w277309 B) : A = B := Matrix.map_injective Int.cast_injective h
theorem w762510 (x : w295602 D.n ℤ) : w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := w895498 D.L (Int.castRingHom ℚ) x

theorem v473848 : w294633 := fun D D' β h => by
  have im : (w343542 β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (w984431 h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := w786551 h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := w106430 β β
  obtain ⟨d', B, -, q', b, -⟩ := w106430 β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : w427199 n ℤ), w277309 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • w277309 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.w499190 (M * (d * d')), ∃ G : w427199 D'.n ℤ, w217210 M G 1 ∧ w277309 G = β * w430843 γ * β' := fun γ g => by
    choose Z z using (((w229411 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : w430843 γ = w277309 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg w277309 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, w418333, w418333, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : w277309 G * β = β * w430843 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := w096662 (by
    rw [w418333, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show w430843 γ * w430843 γ⁻¹ = 1 from (w619373 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have w109143 := (((w229411 D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((w229411 D' M).1 _).2 ⟨⟨fun x => w096662 ?_, ?_⟩, c⟩, s⟩
  · rw [w418333, w418333, w762510, w762510, w680328, f]
    exact w120012 (w994220 h.2.2.1 i i') (w120012 ((w229411 D M).2 γ w109143).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ w109143.2).trans im))
    rw [Set.image_image, Set.image_image, ← v286093.w555126, ← v286093.w555126]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← w932100, ← w932100, ← s]; rfl

end w581521.w234091.v747052
