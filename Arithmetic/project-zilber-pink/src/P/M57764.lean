import P.M01950
import P.M79974
import P.M06449
import P.M25579
import P.M31669

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w767639
open w581521 w581521.Z w581521.Z.v080436 w581521.H w581521.L w581521.w234091 Matrix w060607
attribute [local irreducible] w857491
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : w063846} {L : w148367 n} {M N g g' : w427199 n ℝ} {y : w295602 n ℝ}
theorem w435247 (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem w567507 (g : w265480 F) (b : w524132 R) (k : ℕ) (h : k ≤ 99 := by omega) : w857491^[k] R ≤ F R := (w461592 b).trans ((w435247 (by omega)).trans (g.le R))
theorem w961252 (g : w265480 F) (h : k ≤ 99) : F^[k] R ≤ w733626 F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (w435247 (Nat.zero_le 9)).trans (g.le x)) h R
theorem w327260 {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : w123946 b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem w224887 {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : w123946 b r :=
  w327260 (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def w488775 (X k : ℕ) (M : w427199 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem w942729 (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem w222759 {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem w488775.mul (h : w488775 X k M) (c : n ≤ X) (h' : w488775 X l N) : w488775 X (k + l + 1) (M * N) := fun _ _ => w942729 c fun _ => w222759 (h _ _) (h' _ _)
theorem w007793 {B : w427199 n ℤ} (h : ∀ i j, |B i j| ≤ X) : w488775 X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem w601501 (s : v721114 L X) : w488775 X 4 (w825663 L ℝ) := fun i j => by
  have := w942729 s.1 fun a => (w007793 (s.2 i)).mul s.1 (w007793 (s.2 j)) a a
  simpa [w825663, trace, mul_apply] using this
theorem w810407 (s : v721114 L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : w488775 X 13 (w814766 L y) := fun i j => by
  have a : w488775 X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact w942729 s.1 fun a => w222759 ((h a).trans_eq (pow_one _).symm) (w007793 (s.2 a) i j)
  refine (abs_neg _).trans_le ((w601501 s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : w427199 n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : w427199 n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem w621043 (h : w954675 L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ w814766 L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ w814766 L y *ᵥ v := by
  have t : w178655 L (g *ᵥ y) * g = g * w178655 L y := by
    rw [w178655, w178655, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(w825663 L ℝ * w178655 L _)) *ᵥ _ = _ ⬝ᵥ (-(w825663 L ℝ * w178655 L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.w825663 e]
theorem w542366 (h : y ∈ w715738 L) (u w) : (u ⬝ᵥ w825663 L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ w814766 L y *ᵥ u) * (w ⬝ᵥ w814766 L y *ᵥ w) := by
  have w419095 : ∀ M : w427199 n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, w814766 L y *ᵥ w = -(w825663 L ℝ *ᵥ w178655 L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ w814766 L y *ᵥ u) (b := -2 * (u ⬝ᵥ w825663 L ℝ *ᵥ w)) (c := w ⬝ᵥ w814766 L y *ᵥ w) fun t => by
    have := (w396750 h).posSemidef.dotProduct_mulVec_nonneg (t • u + w178655 L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w419095 (w814766 L y) (w396750 h).1 (w178655 L y *ᵥ w) (t • u), e (w178655 L y *ᵥ w), v594492 h,
      dotProduct_neg (w178655 L y *ᵥ w), w419095 (w825663 L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (w178655 L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem w570138 {α γ} (q0 : 0 < q) (h : w802580 D q α) (m : γ ∈ D.w499190 3) : w802580 D q (w430843 γ * α) :=
  ⟨w846888 (w287438 m) h.1, w377220 q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (w863114 h.2))⟩

theorem w525257 : w514035 := fun F w779923 w293067 _ D R b s l q w735801 q0 α h => by
  obtain ⟨γ, m, P, w785456, w362432, χ, -, w247127, w187560, w850106⟩ := (w293067 D R s).1 _ (w430380 h.1 (mem_connectedComponentIn D.mem))
  have h' := w570138 q0 h m
  rw [← w442933, ← w873907] at w362432 w187560 w850106
  refine ⟨γ, m, ?_⟩
  generalize w430843 γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((v032406 R).trans (w567507 w779923 s.1 1))
  have w034423 : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (v049081 (by omega) (by omega)).trans ((w567507 w779923 w034423 1).trans ((w961252 (k := 2) w779923 (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := w810407 (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, w042049, w182631⟩ := s.2.2 (i, ())
    have := (K.w891315.w085240 R (D.y₀ i) ⟨p, p1, p2, w042049, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ w182631).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : w343542 β * w343542 β⁻¹ = 1 := by rw [← w932100, mul_nonsing_inv _ (w823828 h'.1), w261683]
  have hm : w954675 D.L (w343542 β) := w381899 h'.1.2.2
  have w188036 : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, w343542 β *ᵥ Pi.single j 1 ⬝ᵥ w814766 D.L (w343542 β *ᵥ D.y₀) *ᵥ w343542 β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [w621043 hm e]; simpa using (le_abs_self _).trans (B j j)
  have w321856 : ∀ (T : w427199 D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.w569409 (v481252 D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ w814766 D.L (w343542 β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, w512847⟩ := w863114 h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * w825663 D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ w825663 D.L ℝ *ᵥ w343542 β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * w825663 D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * w825663 D.L ℝ * w343542 β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [w343542] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ w512847 a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * w825663 D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : w622489 _ (P.1ᵀ * w825663 D.L ℤ * Z) = (w430843 P)ᵀ * w825663 D.L ℚ * q • β := by rw [map_mul, map_mul, w512847]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (w622489 _))).ne_zero (w084195 D.mem))
        (mul_ne_zero (by positivity) (w823828 h'.1).ne_zero) this.symm
    have a := w542366 (connectedComponentIn_subset _ _ w362432) (P.1.map Int.cast *ᵥ Pi.single i 1) (w343542 β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ w814766 D.L (w343542 β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← w321856, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ w187560 i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * w825663 D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := w247127 i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((w396750 (connectedComponentIn_subset _ _ w362432)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have w221899 : w488775 X 15 (P⁻¹.1.map Int.cast * w343542 β) := fun i j => abs_le_of_sq_le_sq (by
    have := w850106 ((P⁻¹.1.map Int.cast * w343542 β) *ᵥ Pi.single j 1)
    rw [w321856, mulVec_mulVec _ (P.1.map _), ← mul_assoc, w188036, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (w247127 a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (w007793 fun i j => (w785456 i j).1).mul c w221899 i j
  rw [← mul_assoc, w188036, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine w758391 (w224887 (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := w222759 (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * w343542 β i j = (β i j).num by rw [w343542, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem w194628 (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : w622489 _ B₀ = d • (w825663 D.L ℚ)⁻¹) (S : w427199 D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, w802580 D q α → ∃ γ ∈ D.w499190 3, S (w430843 γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → w427199 D.n ℚ, 𝒜 0 = 1 ∧
      w816164 (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i := by
  have w828684 := Nat.mul_pos d0 q0
  have w456038 : ∀ α, w802580 D q α → (d * q) • α ∈ w935529 D.n ∧ (d * q) • α⁻¹ ∈ w935529 D.n := fun α h => by
    obtain ⟨B, e⟩ := w863114 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (w863114 h.2) d, B₀ * Bᵀ * w825663 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show w622489 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show w622489 _ (w825663 D.L ℤ) = w825663 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (w825663 D.L ℚ)⁻¹ * αᵀ * w825663 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, w973862 h.1, nonsing_inv_mul _ (w084195 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : w802580 D q 1 := ⟨w597340, w377220 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at w828684 w456038
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (w456038 α h).1
  choose r r1 r2 using fun t : w427199 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, w802580 D q β ∧ ∀ α, w802580 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, w802580 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : w427199 D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have w475049 : ∀ i, w802580 D q ((Fin.cons 1 fun i => w430843 (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → w427199 D.n ℚ) i) :=
    Fin.cases o fun i => w570138 q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(w475049 i).1, w377220 w828684 (w456038 _ (w475049 i)).1⟩, w886663 (w475049 i).1, w377220 w828684 (w456038 _ (w475049 i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := w358394 (w475049 i).1 (w456038 _ (w475049 i)).1 (w456038 _ (w475049 i)).2 dvd_rfl (w751940 g)
    obtain ⟨δ, w747348, w583709⟩ := w728312 (w846888 (w846888 (w475049 i).1 (w287438 g)) (w886663 (w475049 i).1)) s c
    exact ⟨δ, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (w475049 i).1)]⟩
  · obtain ⟨S, s, c⟩ := w670186.1 (w014140.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := w772506 w828684 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, w747348, w583709⟩ := w728312 (M := 3) (w846888 h.1 (w886663 b.1)) (mul_mem s (w456038 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (w823828 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem w747348 (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show w430843 _ * w430843 _ = w430843 δ from (w283727 _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), w583709,
      nonsing_inv_mul_cancel_right _ _ (w823828 b.1)]
theorem w599363 : w599279 := fun F w779923 w942729 D R b s l q w735801 q0 => by
  replace l : F R ≤ b := (w961252 (k := 1) w779923 (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((w825663 D.L ℤ).det : ℚ) = (w825663 D.L ℚ).det := Int.cast_det _
  have n : (w825663 D.L ℤ).det ≠ 0 := fun z => w084195 D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := w567507 w779923 s.1 0
  obtain ⟨𝒜, h⟩ := w194628 (B₀ := (w825663 D.L ℤ).det.sign • (w825663 D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (w084195 D.mem), Int.cast_smul_eq_zsmul]; rfl) (w599178 b)
    (fun i j => w758391 (w224887 (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (w942729 D R b s l q w735801 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((w567507 w779923 s.1 9).trans l), h⟩
  have d : (w825663 D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := w825663 D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := w601501 s.2.1 i j
      simp only [w825663, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, w857491 (w857491^[k] R) = w857491^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ w857491^[k] R → b ≤ w857491^[k] R → a * b ≤ w857491^[k + 1] R := fun k _ _ a b => (v904578 a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ w857491^[k] R → b ≤ R → a ^ b ≤ w857491^[k + 1] R := fun k _ _ a b =>
    (v049081 (a.trans (Nat.le_add_right _ _)) ((b.trans (w180749 k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (w180749 _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (w180749 1 R))).trans
    ((w414567 _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (w735801.trans (w180749 _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (w761155 (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((v032406 (w857491^[8] R)).trans_eq (t 8)))

end w399838.Z.w767639
