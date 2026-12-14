import P.M72294

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
variable {D : w063846} {C : D.v410370} {p n : ℕ}
theorem w728465 (α β : w427199 n ℚ) : w933418.v083616 (α * β) = w933418.v083616 α * w933418.v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w501138 : w933418.v083616 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w556455 (k : ℕ) (α : w427199 n ℚ) : w342685 p ((k : ℚ) • α) = (k : w119390 p) • w342685 p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (w626589 p).mapMatrix k α
theorem w061686 {a : w427199 n (w119390 p)} : w929197 1 a 0 ↔ ∀ q, w153377 q 1 a := by simp [w206640]
theorem w450344 (t : w295602 D.n ℚ) : ad D.L (w119390 p) (w929975 p t) = w342685 p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, w929975, w342685, Matrix.sum_apply]
theorem w876351 {t : w295602 D.n ℚ} {θ : w427199 D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : w427199 D.n (w119390 p)} (a : Lie.v298013 D.L g)
    (f : g *ᵥ w929975 p t = w929975 p t) : g * w342685 p θ = w342685 p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← w450344, a.2, f]
  | algebraMap r =>
    rw [show w342685 p (algebraMap ℚ (w427199 D.n ℚ) r) = scalar _ (w626589 p r) from diagonal_map (map_zero (w626589 p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show w342685 p (x + y) = w342685 p x + w342685 p y from map_add (w626589 p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [w439922, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem w578470 {U : w508236 D.n} {θ : w427199 D.n ℚ} {y : w295602 D.n ℝ} (hy : y ∈ w398963 U) (h : ∀ a ∈ U, θ *ᵥ a = a) : w933418.v159054 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem w445624 {a b : w295602 D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem w040802 (hp : p.Prime) (h3 : 3 < p) {u : ℕ → w427199 n ℤ} {γ : w427199 n (w119390 p)} (hu : w977758 u γ) {t : w295602 n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) := by
  let Z : w427199 n ℤ := .of fun i _ => t i
  have : γ * w342685 p (w277309 Z) = w342685 p (w277309 Z) := w773678 hp h3 fun M l => w206640.2 fun q => by
    refine ((w206640.1 (hu M l.1 l.2.2) q).w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w688415 _) (w688415 Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine w439922 _ _ ▸ w418333 _ _ ▸ w206640.1 (w480588 hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [w277309, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem w490111 {α : w427199 n ℚ} {A : w427199 n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : w277309 A = (d : ℚ) • α)
    (h : ∀ q : w661628 p, w153377 q 1 (w342685 p α)) : ∃ B, w277309 B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => w454609 (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem w693582 (k : ℕ) (A : w427199 n ℤ) : w277309 ((k : ℤ) • A) = (k : ℚ) • w277309 A := Matrix.ext fun i j => by
  simp only [w277309, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem w962158.w326740 {N N' : ℕ} {α β : w427199 n ℚ} (h : w962158 N α) (h' : w962158 N' β) : w962158 (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨w277002, w747348, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 w277002, det_mul α β ▸ mul_ne_zero a1 w747348, A * A', B' * B,
    by rw [w418333, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [w418333, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem w962158.v308409 {N : ℕ} {α β : w427199 n ℚ} (h : w962158 N α) (e : β * α = 1) : w962158 N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem w541669.pow {N : ℕ} {η : w427199 n (w119390 p)} (h : w541669 N η) (m : ℕ) : w541669 (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, w061686.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (w061686.1 h.2.2.1 q).pow m,
    w061686.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (w061686.1 h.2.2.2 q).pow m⟩
theorem w356084 {d N : ℕ} {δ : w427199 D.n ℚ} (h : w933418.w940399 D D d δ) (h' : w962158 N δ) : w933418.w940399 D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : w427199 n (w119390 p)} {δ : w427199 n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, w153377 q 1 a ∧ w153377 q 1 a') (hd : d.Coprime p)
  (w807418 : w962158 d δ) (h : w342685 p δ * a = a * η)
include e h in
theorem w346123 : w342685 p δ = w391106 e (mul_eq_one_comm.1 e) η := by
  rw [show w391106 e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd w807418 h
theorem w894199 (hη : w541669 N η) : w962158 N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := w807418
  have k : ∀ {α : w427199 n ℚ} {A z}, w277309 A = (d : ℚ) • α → w342685 p α = a * z * a' → w929197 1 ((N : w119390 p) • z) 0 →
      ∃ B, w277309 B = (N : ℚ) • α := fun hA e' c => w490111 hd h0 (by rw [w693582, hA, smul_comm]) fun q => by
    rw [w556455, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.w078504 (w061686.1 c q)).w078504 (ha q).2
  obtain ⟨A', hA'⟩ := k hA (w346123 e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (w226603 h1 (by
    rw [w346123 e h]
    exact (map_mul (w391106 e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem w110703 (hη : w291098 N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := w807418
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : w427199 n ℤ →ₗ[ℤ] w427199 n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := w490111 (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [w693582, w324053, w693582, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [w556455, w904070, w556455, w346123 e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (w119390 p), ← Nat.cast_smul_eq_nsmul (w119390 p)]
      exact ((ha q).1.w078504 (w061686.1 (h2 k) q)).w078504 (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • w277309 B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd w807418 in
theorem w123808 (q : w661628 p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : w427199 n ℚ →+* w427199 n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((w391106 (mul_eq_one_comm.1 e) e).comp (w626589 p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * w342685 p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem w291098.pow {N : ℕ} {η : w427199 n (w119390 p)} (h : w291098 N η) (m : ℕ) : w291098 (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : w579524 D C p}
theorem v035323.v761929 {P : w300491 e} {y a E} (h : v035323 P ⟨y, a, E⟩) (E' : w387038 e) : v035323 P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, w694113, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * w933418.v083616 β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← w728465, w694113, w501138, Matrix.mul_one]⟩, a2⟩
theorem w445484 {Z : w300491 e} {η j} {𝔱 : w508236 D.n} (h : Eq (Z.v475459 η) (Z.v099498 j)) (z : Z.a * Z.a⁻¹ = 1) (ta : w878625 Z.a 𝔱 η) :
    ∃ β, w036862 D 𝔱 β ∧ w342685 p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have w694113 : w342685 p β * Z.a = Z.a * η := (congrArg (w342685 p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← w439922, e1, w410623, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => w651213 (p := p) ?_⟩, w694113⟩
  have := ta x hx
  rwa [← w694113, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, w847931] at this
omit [Fact p.Prime] in
theorem w793882 {e : Loc p} {Λ ϱ} (h : e.v261831 Λ ϱ) : e.v261831 ⊤ ϱ :=
  ⟨w665324 le_top le_rfl h.1, h.2.1, fun τ a => ⟨w665324 le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.v376620 (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.o153732 {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.v376620 b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.v558972 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.w173738 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.w951349 {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem w362747 (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end w581521.w380013
