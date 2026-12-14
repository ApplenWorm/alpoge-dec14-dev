import P.M06183
import P.M90223
import P.M93026
import P.M30362
import P.M88707
import P.M20186

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w624951.w419496
open w581521 Matrix Complex w581521.L w581521.H.w314652 K Module

theorem v113546 {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : w063846} {y : w295602 D.n ℝ} {R : ℕ}
theorem v347674 {δ : w473129 D.n} (g : w323984 D.L D.y₀ δ) (u : w427199 D.n ℂ) :
    (1 - D.v132842 (v089970 δ y)) * u * D.v132842 (v089970 δ y) = 0 ↔ (1 - D.v132842 y) * (w656176 ℂ δ⁻¹ * u * w656176 ℂ δ) * D.v132842 y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (w619373 (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.v132842 y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (w619373 (R := ℂ) δ).2).mul_left_eq_zero (a := w656176 ℂ δ * _), w957593,
    show v337716 (v089970 δ y) = w656176 ℂ δ *ᵥ v337716 y from (w801708 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    w954675.v926915 (w787498 g) (w619373 _).1, w667727 (w619373 _).2, ← w957593]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (w656176 ℂ δ) (w656176 ℂ δ⁻¹), (w619373 δ).1, one_mul]
instance v752736 {s : Sc} {n j : ℕ} [w219439 s n j] {b : Bool} : v921748 ℂ s (fun x : w529675 n → ℂ => w355409 x b) (j + 4) :=
  have h : v921748 ℂ s (fun a : w529675 n → ℂ => a) (j + 4) := v921748.id'.up'
  .v152324 h.c fun x y => v921748.v987712 (x := (b, x, y)) (h := h)

theorem v512875 {n k : ℕ} {a b : w427199 n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : w581521.F.w249175) (bs : w581521.w006228) (w001209 : w581521.H.w750996)
include lv bs w001209
theorem w349351 (ge : w317122 D 3 R) (m : y ∈ D.X) {u : w427199 D.n ℂ} (h : ∀ δ ∈ D.w499190 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.v132842 (v089970 δ y)) * u * D.v132842 (v089970 δ y) = 0) : w247873 D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.w499190 3) => (((lv D 3).1 _).1 c).1
  refine w994363 w172982 w337615 (S := Set.range fun δ : D.w499190 3 => v089970 δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (w001209 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (v347674 (g _ δ.2) u).2 ?_)
  have := v113546 (fun δ : w473129 D.n => LinearMap.mulLeftRight ℂ (w656176 ℂ δ⁻¹, w656176 ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, w283727, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, w533388, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.v132842 y, D.v132842 y)))
    (T := fun k => {δ ∈ D.w499190 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.w499190 3 | w421579 R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, v512875 (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      v512875 (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (v347674 (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem v537254 (w109143 : w810138.F.w781405) (w131407 : w902212) : w811879 := fun D R y m h ge ay => by
  have B := h.1
  have : w387423 (w975141 B) D 0 := ⟨h⟩
  have : w779472 ℝ (w975141 B) y 0 := ⟨ay⟩
  have w349351 := fun u => w349351 lv bs w001209 ge m (u := u)
  have w246440 := o097893 (w975141 B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at w349351 w246440
  have fin : {δ : D.w499190 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.w499190 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have w942729 : ∀ δ : w473129 D.n, (∀ i j, |δ.1 i j| ≤ c) → w779472 ℝ (w975141 B) (v089970 δ y) 8 := fun δ q =>
    have : ∀ i j, w219439 (w975141 B) (δ.1 i j).natAbs 4 := fun i j => .v146156 ((q i j).trans (Nat.cast_le.2 w246440))
    ⟨v015092 _ 8⟩
  have sc : ∀ {M : w427199 D.n ℂ}, w436018 ℝ ((w975141 B).v836415 20) M → ∀ i j, w123946 (A 21 R) (M i j) := fun q i j =>
    w060607.w758391 ((v783589.w761550.2.2 (A 20 R) _ (w693945.w641148 B)).2 fun t => q (i, j, t)) w693945.w400815.le
  refine ⟨(A 9 (A 40 R)).factorial, w693945.w249014 B (w693945.up w693945.w400815.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 w915672 w905775 i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := w079735 O w c1
  have mv : ∀ (W : w427199 D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ w011396 ℂ a = w011396 ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (w011396 ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (w581521.H.w543396.w600122 (Int.castRingHom ℂ) a).symm
  have := w131407 (w529675 D.n) {f | w704041 ℂ ((w975141 B).v836415 40) f ∧ O.valuation (f pt) < 1} (fun x => (w355409 x true - 1 : w427199 D.n ℂ) i j) (A 40 R) (w693945.w641148 B)
    (o097893 (w975141 B) _ 40) (Set.forall_mem_insert.2 ⟨v132842 (w975141 B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (w529675 D.n → ℂ) → w427199 D.n ℂ, w704041 ℂ ((w975141 B).v836415 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (v122109 w109143 (w := w355409 x true) (w' := w355409 x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => w355409 x true * w355409 x false - 1) (v132842 _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => w349351 _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : w295602 D.n ℂ) = w011396 ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [w011396, Pi.single_apply]; split_ifs <;> simp
    have w780697 : ∀ l, w355409 x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (w355409 x true *ᵥ Pi.single l 1) * w355409 x true := fun l =>
      sub_eq_zero.1 (us (fun x => w355409 x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (w355409 x true *ᵥ Pi.single l 1) * w355409 x true) (v132842 _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [w963047, w758509, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [w780697]
  · have w337609 : ∀ a : w295602 D.n ℤ, v337716 (w729349 (w684624 a)) = w011396 ℂ a := fun a => funext fun i => by simp [v337716, w729349, w684624]
    have w652651 := (v783589.w153067 (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.w499190 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.w046811 (v089970 δ y) i} (w693945.w641148       B) (o097893 (w975141 B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := w942729 δ q; rw [e]; exact sc (M := D.w046811 (v089970                δ y)) (v015092 _ 20) i t.1).1 (w684624 a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (w427907 _ (w729349 (w684624 a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((w355409 x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ w652651
    · replace this : (w355409 x true - 1) *ᵥ v337716 (w729349 (w684624 a)) = 0 := this
      rwa [w337609, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨w617143, w020316⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = w684624 a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (w020316 i).1).symm⟩
    have : ∀ i, w219439 (w975141 B) (a i).natAbs 22 := fun i => .v146156 (by
      have := (w020316 i).2
      rw [w693945.w400815, w684624] at this
      exact_mod_cast this)
    show (w355409 x true - 1) *ᵥ v337716 (w729349 (w684624 a)) = 0
    rw [w337609, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (w355409 x true *ᵥ w011396 ℂ a - w011396 ℂ a) i) ⟨v132842 _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine w915672 a (fun v w573381 => funext fun l => ofReal_injective ((congrFun (w427907 v _) l).symm.trans (congrFun (v407508
      (w349351 _ fun δ g q => ?_) w573381) l))) i
    have e : Commute (ad D.L ℂ (v337716 (w729349 (w684624 a)))) (D.w046811 (v089970 δ y)) := (sub_eq_zero.1 ((w343292 _ _).symm.trans
      ((congrArg _ (funext fun l => w617143 _ ⟨δ, g, q, l, rfl⟩)).trans w611040))).symm
    rw [mul_assoc, (show Commute _ (D.v132842 (v089970 δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, w964983.P.w529629 ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := w942729 δ q
    have : w779472 ℂ (w975141 B) ((D.v132842 (v089970 δ y)).map σ.symm) 21 := ⟨fun t => (v783589.w085240 _ _ (sc (v015092 _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.v132842 (v089970 δ y)).map σ.symm) * w355409 x true * (D.v132842 (v089970 δ y)).map σ.symm) (v132842 _ 40)
      fun i j => by
        simp only [p1]
        exact w905775 ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.v132842 (v089970 δ y)).map σ.symm) = D.v132842 (v089970 δ y) from σ.mapMatrix.apply_symm_apply _] at this

end w399838.w624951.w419496
