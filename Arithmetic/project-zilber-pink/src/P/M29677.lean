import P.M67650

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix NumberField
open E (w870640)
open W (v699051 w748115)
open w926680 (w871141)

def w552144 : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : w063846) (ε : w427199 D.n F), v699051 D → ε ∈ w481399 D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ w481399 D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : w063846) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → w427199 D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (v699051 D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ w748115 D D₁ (w622489 ℚ ι) 1 (w825663 D₁.L ℤ).det.natAbs ∧
      (w825663 D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (w825663 D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.w137743 D, ∃ ω' ∈ W.w137743 D₁, w622489 ℚ ι * ω = ω' * w622489 ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.w137743 D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * w622489 F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ w481399 D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    w825663 D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * w825663 D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (w825663 D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem w215329 {T : w427199 n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem w638888 {T : w427199 n K} {S : w427199 m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : w427199 m K} {B B' : w427199 n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := w215329 h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem w815650 {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : w789840 d A) : w789840 q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem w907436 {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : w789840 d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem w119535 {L : w148367 n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (w825663 L ℂ * A) i j)) :
    w789840 ((w825663 L ℤ).det * d).natAbs A := w907436 fun i j => by
  have : (w825663 L ℂ).adjugate * (w825663 L ℂ * A) = (((w825663 L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← w323583 (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem w848276 [CharZero K] (D : w063846) {X Y : w427199 D.n K} (h : X ∈ w481399 D.L K) (h' : Y ∈ w481399 D.L K) : X * Y = Y * X :=
  w231635 fun x => w581521.L.w304938 D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, w061318 h, w061318 h' x, h' x, w061318 h', h' (X *ᵥ x), w061318 h, mul_assoc])
theorem w540021 {K' : Type} [Field K'] (f : K →+* K') {L : w148367 n} {L' : w148367 m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  v957874 _ (by simp [w581521.L.w611040]) (fun x y p q => by
    rw [mulVec_add, w581521.L.w512220, w581521.L.w512220, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, w581521.L.w758509, w581521.L.w758509, Matrix.mul_smul, Matrix.smul_mul, ← w143256 f, ← v481252, ← v620471, ← v620471, ← v817012, ← v817012, h]
end

theorem w033020 (hA : w810138.F.w781405) (hB : w552144) : w339430 := by
  classical
  refine fun D w563522 f => ⟨((w825663 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf w844360 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : w427199 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, w844360 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, w910061, dt, ci⟩, one, e1, e2, w168457, om, kl, w807418⟩ := hB F D ε w563522
    (fun y => w506545 (algebraMap F ℂ) (by rw [v817012, v817012, v620471, hε])) (w506545 (algebraMap F ℂ) (by rw [v817012, id])) (fun z => ε0 (by rw [z, v674970]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (w543918 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← v817012] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, w506545 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have w456038 : (w825663 D₁.L ℂ).det ≠ 0 := w581521.L.w084195 D₁.mem
  obtain ⟨J, w997307, w683407⟩ : ∃ J, w650035 F J ∧ w825663 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * w825663 D.L ℂ :=
    ⟨((w825663 D₁.L F)⁻¹ * (Pᵀ * w825663 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← w323583 (algebraMap F ℂ), ← v817012, mul_nonsing_inv_cancel_left _ _ (w581521.L.w084195 D₁.mem).isUnit, v817012, w323583]; rfl⟩
  have w370917 : w650035 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := w215329 w456038 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← w323583 (x τ), ← v817012, ← Matrix.mul_assoc, w683407, ← w323583 (algebraMap F ℂ), ← transpose_map, ← v817012, ← v817012]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : w509195) : ∃! τ, τ ∈ Finset.univ.image x ∧ w822690 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have w903079 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (w825663 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← w323583 (algebraMap F ℂ), ← v817012, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (w807418 i k).map (algebraMap F ℂ).toIntAlgHom
  have w195518 (z) (m : z ∈ F) : ∃ ω ∈ w481399 D₁.L ℚ, P.map (algebraMap F ℂ) * w871141 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show w871141 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← v817012, h.2]; rfl⟩
  replace w168457 := w540021 (algebraMap F ℂ) w168457
  replace e1 := (v817012 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * w622489 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, v817012]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have w022695 : J * ε' = J := (w638888 w456038 w683407 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (w622365 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using w638888 w456038 w683407 (w168457 y) ((w581521.L.w003932 y).trans (mul_neg _ _).symm) ((w581521.L.w003932 _).trans (mul_neg _ _).symm)
  have or (σ : w509195) (n : ¬ w822690 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := w195518 z m
    have p : w871141 ω * J = z • J := by
      simpa using w638888 w456038 w683407 (A := w871141 ω) (A' := w871141 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (w622365 (w543918 (Rat.castHom ℂ) c)) (by simp)
    have p' : w871141 ω * J.map σ = σ z • J.map σ := by
      rw [← w085679 σ, ← v817012, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have w403562 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * w622489 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [v817012, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', w398216 e⟩), Matrix.zero_mul], ← w548210 (w540095 w997307 w370917) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, w022695] at this
  have w707046 : J * J' ∈ w481399 D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, w168457, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have w030712 : J * J' * J = J := by rw [Matrix.mul_assoc, w403562, w022695]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [w168457, mulVec_mulVec, w403562, w061318 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, w403562, w061318 hε, ← Matrix.mul_assoc, w022695]
  have z0 (D : w063846) : 0 < (w825663 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => w581521.L.w084195 (R := ℚ) D.mem
    ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (w825663 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (w825663 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (w825663 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨w910061.1, w910061.2.1, w910061.2.2.1, w910061.2.2.2.1, w910061.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), w910061.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨w403562, w022695, e1, by rw [Matrix.mul_assoc, e2, w022695], w707046, fun ω c => ?_, fun y => ?_⟩, w997307, w370917,
      w815650 ?_ (w119535 (L := D₁.L) (d := discr F) fun i j => ?_), w815650 ?_ (w119535 w903079), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (w825663 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← w030712, ← Matrix.mul_assoc, w848276 D₁ c w707046, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, w022695]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← w061318 w707046, mulVec_mulVec, w030712]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [w683407, ← w581521.L.w804354, ← transpose_mul]; exact w903079 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end w581521.w608183.w421579
