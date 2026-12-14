import P.M67260
import P.M23114

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open L (w954675 w178655 w582246)
open R (w139207 w174673)
open w810138 (w163463 w654877)
open w692049 (w277309 w962158)
open scoped Kronecker
variable {n : ℕ} {Λ : w148367 n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : w427199 n S}

theorem w537118 (w407511 : w810138.w672972) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → w163463 Z = P' * A * P → w654877 c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.w537118 w407511 κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : w163463 (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have w694113 : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, w694113]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem w883293 (f : S →+* S') (h : w954675 Λ P) : w954675 Λ (P.map f) := w174673.2 (by
  ext k p; simpa [mul_apply, w139207] using congrArg f (congrFun (congrFun (w174673.1 h) k) p))
abbrev w646443 (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def w193074 (P : w427199 n S) : Matrix (w646443 n) (w646443 n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem w895090 : w193074 (P * Q) = w193074 P * w193074 Q := by simp [w193074, fromBlocks_multiply, mul_kronecker_mul]
theorem w509421 (h : P * Q = 1) : w193074 P * w193074 Q = 1 := by rw [← w895090, h, w193074, one_kronecker_one, fromBlocks_one]
theorem w259288 (f : S →+* S') : (w193074 P).map f = w193074 (P.map f) := by ext (a | a) (b | b) <;> simp [w193074]
theorem w794416 : (w193074 P)ᵀ = w193074 Pᵀ := by ext (a | a) (b | b) <;> simp [w193074]
theorem w901565 {A : Subring S} (h : P ∈ A.matrix) : w193074 P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def w490593 := adjugate (w825663 Λ S ⊗ₖ w825663 Λ S)
variable (Λ S) in
def w056814 : Matrix (w646443 n) (w646443 n) S := fromBlocks 0 (-(w490593 Λ S * (w139207 Λ S)ᵀ * w825663 Λ S)) ((w825663 Λ S ⊗ₖ w825663 Λ S).det • w139207 Λ S) 0
theorem w406193 (f : S →+* S') : (w056814 Λ S).map f = w056814 Λ S' := by
  have k : f.mapMatrix (w825663 Λ S ⊗ₖ w825663 Λ S) = w825663 Λ S' ⊗ₖ w825663 Λ S' := by ext; simp [w825663]
  rw [w056814, w056814, w490593, w490593, ← k, ← f.map_adjugate, ← f.map_det]
  generalize w825663 Λ S ⊗ₖ w825663 Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [w139207, w825663, mul_apply]
theorem w617177 (A : Subring S) : w056814 Λ S ∈ A.matrix := w406193 (Int.castRingHom S) ▸ fun i j => intCast_mem A (w056814 Λ ℤ i j)
theorem w176694 {F : Type} [Field F] [CharZero F] (D : w063846) : (w825663 D.L F ⊗ₖ w825663 D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.w084195 D.mem)) (pow_ne_zero _ (L.w084195 D.mem))
theorem w464427 (u : IsUnit (w825663 Λ S ⊗ₖ w825663 Λ S)) (h : w954675 Λ P) (e : P * Q = 1) : w056814 Λ S * w193074 P = w193074 P * w056814 Λ S := by
  have w456038 : w825663 Λ S * P = Qᵀ * w825663 Λ S := by
    nth_rewrite 2 [← h.w825663 e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have w475049 : (P ⊗ₖ P) * w490593 Λ S = w490593 Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, w456038, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, w490593, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [w056814, w193074, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    w174673.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w475049, Matrix.mul_assoc _ _ P, w456038, Matrix.mul_assoc _ _ (w139207 Λ S)ᵀ, ← transpose_mul,
    ← w174673.1 (h.v308409 e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem w147741 (D : w063846) : (w056814 D.L ℝ)ᵀ * w193074 (D.w569409 D.y₀) = w193074 (D.w569409 D.y₀) * w056814 D.L ℝ := by
  have q : D.w569409 D.y₀ = -((w178655 D.L D.y₀)ᵀ * w825663 D.L ℝ) := by rw [R.w420966 D.mem]; rfl
  have w419095 : (D.w569409 D.y₀)ᵀ = D.w569409 D.y₀ := D.mem.2.1
  have a1 : ((w825663 D.L ℝ ⊗ₖ w825663 D.L ℝ).det • w139207 D.L ℝ)ᵀ * D.w569409 D.y₀ =
      (D.w569409 D.y₀ ⊗ₖ D.w569409 D.y₀) * -(w490593 D.L ℝ * (w139207 D.L ℝ)ᵀ * w825663 D.L ℝ) := by
    rw [q, show ∀ X : w427199 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w490593 D.L ℝ),
      w490593, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (w139207 D.L ℝ), ← w174673.1 (w582246 D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, w419095, transpose_transpose] at a2
  simp only [w056814, w193074, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def v665522 (f : S →+* S') : (w427199 n S)ˣ →* (w427199 n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : w063846)
def w892023 (P : (w427199 D.n ℚ)ˣ) : Prop := (∃ N, w962158 N P.1) ∧ ∀ l : w661628 0, ∃ g k : (w427199 D.n ℚ_[l.1.1])ˣ, w954675 D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ v665522 (Rat.castHom _) P = g * k
def w583508 (c : ℝ) := {P // w892023 D P ∧ ∃ χ, w654877 c ((v665522 (Rat.castHom ℝ) P).1ᵀ * D.w569409 D.y₀ * (v665522 (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem v383748 (w624511 : w810138.w831177) (w407511 : w810138.w672972) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : w583508 D c => P.1⁻¹.1 * w139207 D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := w537118 w407511 (w646443 D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(w056814 D.L ℝ * w056814 D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (w646443 D.n) (w646443 D.n) ℤ =>
    (w825663 D.L ℚ ⊗ₖ w825663 D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, w902116⟩, χ, w⟩, rfl⟩
  have w187560 := ((w624511 _ _ c _ χ hc w).2 _ χ w).1
  have w850106 := ((w624511 _ _ _ _ _ m0 ((w624511 _ Unit _ _ _ (pow_pos hc 2) w187560).1 _ m0 (min_le_right _ _))).2 _ χ
    ((w624511 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (w193074 P⁻¹.1 * w056814 D.L ℚ * w193074 P.1).map (Rat.castHom F) =
      w193074 (v665522 (Rat.castHom F) P)⁻¹.1 * w056814 D.L F * w193074 (v665522 (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, w259288, w259288, w406193]; rfl
  obtain ⟨Z, w512847⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = w193074 P⁻¹.1 * w056814 D.L ℚ * w193074 P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      w454609 (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := w902116 ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (w901565 b') (w617177 (Λ := D.L) _)) (w901565 b)
        rw [← one_mul (w056814 _ _), ← w509421 g.inv_mul, mul_assoc (w193074 g⁻¹.1), ← w464427 ((isUnit_iff_isUnit_det _).2 (w176694 D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (w193074 g.1), ← w895090, ← w895090, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (w509421 (Units.mul_inv _)) (by rw [← y, ← w512847]; ext; simp [w163463])
      (by rw [w794416, ← w895090, ← w895090]; exact w850106) (by
        have : 0 < (D.w569409 D.y₀).det := D.mem.2.det_pos
        rw [w193074, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (w147741 D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [w512847, w193074, w056814, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (w176694 (F := ℚ) D)]
theorem w655496 (γ : w473129 n) : w962158 1 (v665522 (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem w512806 {N : ℕ} {P : (w427199 n ℚ)ˣ} (h : w962158 N P.1) (l : w661628 0) (c : N.Coprime l.1.1) :
    (v665522 (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (v665522 (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (v779951.1 (w318890 (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(w783424 h.1).1 this.1, (w783424 h.1).1 this.2⟩
theorem w892023.mul {P} (h : w892023 D P) (γ : w473129 D.n) : w892023 D (P * v665522 (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, w962158.w326740 a (w655496 γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := w512806 (w655496 γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem v929462 {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : w954675 D.L a.1) (d : w015127 N a) : ∃ P, w892023 D P ∧ w015127 1 (a⁻¹ * w705934 p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ w015127 N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.v804236 hp d.1
    have : ∀ (q : w661628 p) (b : w427199 D.n (w119390 p)), w153377 q 1 ((N : w119390 p) • b) → w153377 q 1 ((M : w119390 p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.w252948 q d.1).ne', w783424 d.1] at k
      rwa [← mul_inv_cancel₀ (K.w252948 q m0).ne', w783424 m0, e]
    exact ⟨M, c, v779951.2 ⟨m0, fun q => ((v779951.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := w023898 (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, w694113⟩ := w581521.w710869.w502884 B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • w277309 P * (N : ℚ)⁻¹ • w277309 Y' = 1 := by
    rw [smul_mul_smul_comm, ← w418333, ← w694113, ← Nat.cast_pow, w693582, K.w086039, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (w427199 D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have w807418 : w962158 N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : w626589 p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (w626589 p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : w427199 D.n ℚ, w342685 p ((N : ℚ)⁻¹ • A) = w626589 p (N : ℚ)⁻¹ • w342685 p A := fun A => Matrix.ext fun i j => map_mul (w626589 p) _ _
  obtain ⟨E, hE⟩ : ∃ E, w342685 p (w277309 B) - (N : w119390 p) • a.1 = (N : w119390 p) ^ 2 • E :=
    ⟨w626589 p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have w680519 : ∀ q, w153377 q 1 E := fun q => (w783424 (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := w119390 p), ← hE]; exact w206640.1 hB q)
  let φ : w427199 D.n ℤ →+* w427199 D.n (w119390 p) := (w626589 p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨w456038, w475049⟩ := w581521.w710869.w780783 (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (w119390 p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (w705934 p P₀).inv_mul)
  have k : w015127 1 (a⁻¹ * w705934 p P₀) := w433190.2 fun q =>
    ⟨w486274 ((congrArg (a⁻¹.1 * ·) (s _)).trans w456038) <| (w688415 X).add (((v779951.1 d).2 q).2.w078504 (((w680519 q).w078504 (w688415 X)).add (w688415 Y))),
      w486274 ((congrArg (· * a.1) (s _)).trans (w475049.trans (sub_eq_add_neg _ _))) <| (w688415 X').add ((w688415 Y').w078504 (w680519 q)).v480196⟩
  refine ⟨P₀, ⟨⟨N, w807418⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (w512806 w807418 l (e ▸ c)).1, (w512806 w807418 l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨v665522 f a, v665522 f (a⁻¹ * w705934 p P₀), w883293 f h, (w433190.1 k ⟨l.1, e⟩).1, (w433190.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem w236986 (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) : w299519 := fun D => by
  obtain ⟨c, hc, H⟩ := R.w410811 w293067 w079641 D.n
  let ρ := v665522 (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, w892023 D P → ∃ (γ : w473129 D.n) (y : w583508 D c), y.1 = P * v665522 (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (v665522 (Rat.castHom ℝ) (v665522 (Int.castRingHom ℚ) γ)).1 = w163463 γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, w063846.w569409] using w
  cases isEmpty_or_nonempty (w583508 D c)
  · refine ⟨1, ∅, by simp, fun p N a hp w109143 d => ?_⟩
    obtain ⟨a, rfl⟩ := w109143.1
    obtain ⟨P, g, -⟩ := v929462 hp w109143.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : w583508 D c => y.1⁻¹.1 * w139207 D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → w954675 D.L (a.1 * b.1⁻¹).1 := fun a b e => w174673.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, w954675 D.L (ρ _).1 := fun y => w883293 _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z w617143 w020316 w209388 using fun y => R.w816276 _ _ _ D.mem _ ((h1 y).w715738 (Units.mul_inv _) D.mem)
  have w574720 := fun y => (w209388 y).symm ▸ L.w421469 (Y y) (mem_connectedComponentIn (w617143 y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((v383748 w624511 w407511 hc).prod (R.w039743 D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, w617143 y, w020316 y⟩)
  choose M hM using fun y : w583508 D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp w109143 d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact w962158.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := w109143.1
  obtain ⟨P, g, k⟩ := v929462 hp w109143.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : w954675 D.L (ρ _).1 := w883293 _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.w554838 (h1 y) (Units.mul_inv _) D.mem (w574720 y) (e2 ▸ w574720 x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := w962158.w326740 (hM y) (w962158.v308409 (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.w991203.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.w407083 a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.v308409 (Units.mul_inv _), fun _ => R.w554838 a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (w318890 (w655496 γ))).v376620 (y := a⁻¹ * w705934 p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem w480758 (w008642 : w074782) : w216203 := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (w008642 D 𝔱 x m).2
  obtain ⟨P, e⟩ := w581521.w710869.v516095 (f := toLin' (ad D.L ℚ (w684624 t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => v286093.w458269 ⟨m.1.1, m.1.2.1, fun v k => by
      rw [w618419 m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.w519622, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end w581521.w380013.w710869
