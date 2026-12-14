import P.M79938
import P.M95602

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w006108
open Matrix w581521.L w581521.w063846 w581521.w234091.w475849
open w581521.v286093 (w680328 w928618)
open w810138 (w163463)
open w810138.w645496.T (w798397 v908891 v252668 v655071)
variable {n : ℕ} {D : w063846} {U W : w508236 D.n} {x y w z : w295602 D.n ℝ} {N : ℕ} {v : w427199 D.n ℤ} {t : w295602 D.n ℤ} {γ : w473129 D.n}

theorem w812610 (A : w427199 n ℤ) : (w163463 A).trace = (A.trace : ℤ) := by simp [trace, w163463]
theorem w954770 {A B : w427199 n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := w230523.Z.w035924 (h i) fun l => k l j
theorem w419095 (h : y ∈ D.X) : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 h).1
theorem v381367 (s1 : w810138.v532899) (w624511 : w810138.w831177) (w407511 : w810138.w672972) : w175482 := fun D P P' c hc => by
  obtain ⟨C, H⟩ := v908891 (κ := Fin D.n) s1 w624511 w407511 hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : w473129 D.n) (Z : w427199 D.n ℝ), w163463 γ.1 * (w163463 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show w163463 γ.1 * w163463 γ⁻¹.1 = 1 from (w619373 γ).1, one_mul]
    change (w163463 P.1)ᵀ * _ * w163463 P.1 * _ = ((w163463 P'.1)ᵀ * _ * w163463 P'.1 * _)ᵀ
    simp only [w798397, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, w419095 hx', mul_assoc]
    rw [← mul_assoc (D.w569409 x), ← e, mul_assoc]) (by
    rw [← w798397, w812610, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := w954770 (B := P⁻¹.1) (w954770 (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (w295602 n ℝ)} (h : ∀ i, w729349 (w684624 (Pi.single i 1)) ∈ W) (w : w295602 n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [w729349, w684624, Pi.single_apply]; split_ifs <;> simp
theorem w744206 (v : w427199 n ℤ) (a : w295602 n ℤ) : w163463 v *ᵥ w729349 (w684624 a) = w729349 (w684624 (v *ᵥ a)) := by
  funext i; simp [w163463, w729349, w684624, mulVec, dotProduct]
theorem v345744 (h : ∀ i, w684624 (v *ᵥ Pi.single i 1) ∈ W) (w : w295602 D.n ℝ) : w163463 v *ᵥ w ∈ w398963 W :=
  all (W := (w398963 W).comap (w163463 v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, w744206]; exact w663332 (h i)) w
theorem v253188 (o : D.w496948 U y) (m : w ∈ w398963 U) (k : ∀ z ∈ w398963 U, w ⬝ᵥ w825663 D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (v286093.w716345 o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, w928618, k _ (v286093.w443828 o m), neg_zero] at this
  exact this.false
section
variable (p : D.v547096 U N v)
include p
theorem v918797 : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem v527400 (w : w295602 D.n ℝ) : w163463 v *ᵥ w ∈ w398963 U := v345744 (fun _ => (p.2 _).1) w
theorem v638756 (w : w295602 D.n ℝ) (hz : z ∈ w398963 U) : (w163463 v *ᵥ w) ⬝ᵥ w825663 D.L ℝ *ᵥ z = N * (w ⬝ᵥ w825663 D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (w825663 D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (w163463 v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • w729349 _ - w163463 v *ᵥ _) ⬝ᵥ _ = 0
  rw [w744206, show ∀ a b : w295602 D.n ℚ, (N : ℝ) • w729349 a - w729349 b = w729349 ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [w729349]]
  exact v286093.w211200 (dotProductBilin ℝ ℝ (w729349 ((N : ℚ) • w684624 (Pi.single i 1) - w684624 (v *ᵥ Pi.single i 1))) ∘ₗ (w825663 D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((v286093.w330584 _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.w496948 U y)
include o
theorem w042049 (m : w ∈ w398963 U) : w163463 v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (v253188 o (sub_mem (v527400 p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, v638756 p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem w182631 : (w163463 v)ᵀ * D.w569409 y = D.w569409 y * w163463 v := w307637 fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.w569409 y *ᵥ w163463 v *ᵥ b) = (w163463 v *ᵥ a) ⬝ᵥ D.w569409 y *ᵥ w163463 v *ᵥ b := fun a b => by
    rw [w928618, w928618, v638756 p a (v286093.w443828 o (v527400 p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.w569409 y *ᵥ b = b ⬝ᵥ D.w569409 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, w419095 o.1, dotProduct_comm]
  refine mul_left_cancel₀ (v918797 p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem w682313 : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : w163463 v * w163463 v = (N : ℝ) • w163463 v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, w042049 p o (v527400 p _), smul_mulVec]
  have := v252668 (P := (N : ℝ)⁻¹ • w163463 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (v918797 p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (v918797 p), Fintype.card_fin] at this
  rw [← w812610, w798397, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (v918797 p).le]
theorem w487574 (h : ∀ i, w684624 (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  w619814.1 (((w398963 W).smul_mem_iff (v918797 p).ne').1 (w042049 p o (w663332 m) ▸ v345744 h _))
end
theorem v276023 {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem w120055 (w222901 : w112019) (P : w473129 D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.v035323 P c y → D.w496948 U y → D.v699124 U N →
    w591806 U (C * N ^ 2) ∧ ∃ v, D.v547096 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := w222901 D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => v276023 (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨w487574 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem v505063 (a : w290982 D U t x) : ad D.L ℝ x *ᵥ w729349 (w684624 t) = 0 := a.2 _ a.1 (w567354 _)
theorem w224287 (w497427 : F.w973823) (o : D.w496948 U y) (m : x ∈ D.v460018 U y) (a : w290982 D U t x) (b : w290982 D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (w684624 t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (w684624 t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ w729349 w = 0 := fun w k => b.2 w k.1 (by rw [w605519, z w k, neg_zero])
  have e := ((w497427 D ⊥ y (v286093.w536226 o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (v511422 _ _ _).trans (by
      rw [z u k, z w l, w611040, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, v286093.w627527 bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := w769347 o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from w922871 (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((w934931 (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, w442435.ge ⟨m.2, w034229.2 ?_⟩⟩).2)
  rw [← w691207, mulVec_sub, w605519 _ x, w605519 _ y, v505063 a, v505063 b, sub_self]
  exact zero_mem _
theorem w921872 (h : w323984 D.L D.y₀ γ) (a : w290982 D U t x) : w290982 D (U.map (w430843 γ).mulVecLin) (γ.1 *ᵥ t) (v089970 γ x) := by
  refine ⟨⟨_, a.1, (w680328 _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [w680328] at e
  have e' : ad D.L ℝ x *ᵥ w729349 b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (w619373 γ).2, ← mulVec_mulVec, (w954675.w059037 (w787498 h) b (w684624 t)).trans e, mulVec_zero])
  rw [w776185, mulVecLin_apply, v286093.w149188, v286093.w555126]
  exact (w954675.w059037 (w787498 h) x (w729349 b)).symm.trans (by rw [e', mulVec_zero])
theorem w713683 (h : w323984 D.L D.y₀ γ) : (w163463 γ.1)ᵀ * D.w569409 (v089970 γ x) = D.w569409 x * w163463 γ⁻¹.1 := by
  change (w656176 ℝ γ)ᵀ * -(w825663 D.L ℝ * w178655 D.L (w656176 ℝ γ *ᵥ x)) = -(w825663 D.L ℝ * w178655 D.L x) * w656176 ℝ γ⁻¹
  rw [w954675.w178655 (w787498 h) (w619373 γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, w924887 h]
theorem w313531 (h : ad D.L ℝ x *ᵥ w729349 (w684624 t) = 0) : (w163463 (ad D.L ℤ t))ᵀ * D.w569409 x = D.w569409 x * w163463 (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (w729349 (w684624 t))) := sub_eq_zero.1 (by rw [← w343292, h, w611040])
  have e : w163463 (ad D.L ℤ t) = ad D.L ℝ (w729349 (w684624 t)) := by
    rw [w691207, w773200]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show w163463 (-ad D.L ℤ t) = -w163463 (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, w063846.w569409, neg_mul_neg, mul_neg,
    ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem w823203 (w222901 : w112019) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (w942729 : w481345) (bs : w175482) :
    w561525 := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := w942729 D
  obtain ⟨C1, h1⟩ := w120055 w222901 P hc
  obtain ⟨w171972, h2⟩ := w120055 w222901 P' hc
  obtain ⟨w534748, h3⟩ := bs D P P' c hc
  obtain ⟨w790561, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := v024928 ((2 * (C w171972 * .X ^ 2 + C ⌈w790561⌉₊ * (.X + 1) + C ⌈w534748⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r w109547 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, w138154, -⟩ := w924829 D U y w109547.1
  obtain ⟨N, nb, w833574⟩ := (ha (D.w481399 U) _ ((ha U _ (h1 U y X r w109547.1 d).1).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2).1 y w138154
  obtain ⟨v, w165243⟩ := ((w924829 D _ y w138154).2.1 N).1 w833574
  obtain ⟨S, S1, w649985⟩ := v655071 (w171972 * X ^ 2 + ⌈w790561⌉₊ * (Y + 1) + ⌈w534748⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : w295602 D.n ℝ) => ∃ V t, D.w496948 V p ∧ D.v547096 V X (of fun i j => d (0, i, j)) ∧
      w290982 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - w163463 (of fun i j => d (2, i, j)) *ᵥ y ∈ w398963 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, w560602, w531508⟩ ⟨V', t', w747348, w583709, w462446, w810668, w623347⟩
    obtain rfl := le_antisymm (w487574 a2 a1 fun _ => (w583709.2 _).1) (w487574 w583709 w747348 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (w304938 D.mem
      (by rw [w773200, w773200, w560602, w810668] : ad D.L ℚ (w684624 t) = ad D.L ℚ (w684624 t'))) i)
    refine w224287 w497427 w747348 ⟨a1.1, ((w398963 V).smul_mem_iff (v918797 w165243).ne').1 ?_⟩ a3 w462446
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w531508 w623347)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have w148394 := ((w497427 D U y w109547.1).1 x m).1
  have o' := (v286093.v159054 lv w599009 g w148394).1
  obtain ⟨-, v', w133115, w747348⟩ := h2 _ _ X r' o' (v286093.w497516 g d)
  have p' := w921872 g pi
  have w583709 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (w313531 (v505063 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ w825663 D.L ℤ *ᵥ γ.1 *ᵥ t = v027078 D t t := by
      conv_rhs => rw [v027078, ← w924887 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← w891079, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have w462446 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [w798397, w798397, transpose_mul, mul_assoc, w713683 g, ← mul_assoc, w182631 w165243 (w924829 D U x w148394).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (w307637 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, w928618, w928618, v286093.w344376 w138154 m.2 (v527400 w165243 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact w682313 w165243 w138154)
  refine w649985 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', w133115, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(w747348 i j).trans (Nat.cast_le.2 (by omega)), (v276023 (w583709 i j)).trans (Nat.cast_le.2 (by omega)),
      (v276023 (w462446 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := w042049 w165243 w138154 hz
    rw [mulVec_sub, v253188 w138154 (v527400 w165243 u) fun z k => (v638756 w165243 u k).trans (mul_eq_zero_of_right _
      (((w883369 D).2 y w109547.1.1).2.2 U ((w485162 D U y).2 w109547).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • w163463 γ.1 *ᵥ x - w163463 (γ.1 * v) *ᵥ y ∈ _
    rw [w798397, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact v286093.w035153 (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem v620471 {V : w508236 D.n} (o : D.w496948 U x) (hy : y ∈ D.X) (hm : U ≤ D.v804134 y) (m : x - y ∈ w398963 U) (a : D.w668408 V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.v804134 x) : D.w668408 (U ⊔ V ⊓ w568142 D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ w568142 D U U, ∀ u' ∈ U ⊔ V ⊓ w568142 D U U, ad D.L ℚ u *ᵥ u' ∈ D.v804134 y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ w568142 D U U, ∀ u' ∈ V ⊓ w568142 D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ w568142 D U U, ∀ u' ∈ U ⊔ V ⊓ w568142 D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', w681963, rfl⟩ := Submodule.mem_sup.1 p'
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, w605519 e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (w215466.1 w681963.2 c hc)))
      (add_mem (l (neg_mem (w215466.1 he.2 c' hc'))) (k e he e' w681963))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, w215466.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(w958473 hy).2.1, ?_⟩ : D.v804134 x ≤ D.v804134 y) (b u p.1 u' p'.1)⟩
  · rw [v511422, w605519 u]
    exact add_mem (w215466.1 p'.2 _ (w215466.1 p.2 c k)) (neg_mem (w215466.1 p.2 _ (w215466.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (v286093.w627527 le_sup_right (w442435.ge ⟨a.2.2, w990276.2 fun φ => w215466.2 fun c k => ?_⟩))
      (v286093.w627527 le_sup_left m)
    rw [w605519, ← w194913]
    exact neg_mem (w990276.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (v286093.w627527 hm m) (w958473 hy).2.2

theorem w673434 (w293067 : w883958) (w222901 : w112019) (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (w942729 : w481345) (w874698 : v206540) : w811975 := fun D => by
  obtain ⟨c, PP, hc, R⟩ := w293067 D
  obtain ⟨a, ha⟩ := w942729 D
  choose C1 h1 using fun P : w473129 D.n => w120055 w222901 P hc
  obtain ⟨k, hk⟩ := v024928 ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d w040329 => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 lv w599009 g ((w497427 D U y o).1 x m).1).1
  have e := (w599009 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [v286093.w555126] at e
  obtain ⟨V, a1, a2, d'⟩ := (((w874698 D).2 x m.1).2 N₁ w040329).1 γ hγ
  obtain ⟨w747348, w583709⟩ := v620471 o' (v286093.w688049 g o.1) (e ▸ Submodule.map_mono hm) ((v286093.v159054 lv w599009 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (v286093.w497516 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (w115923 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, w807418⟩ := (ha _ _ (v479243 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (w115923 w747348)
  have := (((w874698 D).2 _ w747348.1).2 N ⟨_, w747348, w583709, w807418⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end w581521.w234091.w006108
