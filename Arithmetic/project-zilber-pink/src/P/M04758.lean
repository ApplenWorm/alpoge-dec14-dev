import P.M61164
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset Polynomial

def w497977 (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem w497977.const (n : ℕ) : w497977 fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem w497977.v011996 : w497977 fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem w497977.mul {f g : ℕ → ℕ} : w497977 f → w497977 g → w497977 fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem w497977.add {f g : ℕ → ℕ} : w497977 f → w497977 g → w497977 fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem w497977.pow {f : ℕ → ℕ} (n : ℕ) : w497977 f → w497977 fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem w883369 {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def w381933 {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * v129527 C l * σ')}
theorem w847820 {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (w849597 : w806956 1 C) (w093081 : w142759 (R C)) (hG : w544874 G) (b : w325014 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (w486047 : 2 ≤ V) (w285140 : d ≤ V) (w591753 : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : w433119 V (-J (Fin g) ℚ) 1 σ σ')
    (w066881 : w544874 (-(J (Fin g) ℝ * (R σ * u * R σ')))) (w894543 : ∀ k, w325014 (J (Fin g) ℚ) (σ * v129527 C k * σ') (-(σ * v129527 C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ w544874 (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' w381933 V C σ σ') ∧ ∀ A ∈ w381933 V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ w381933 V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := w093081.v280951 hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.w641847, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), w588463 y.w641847, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [w588463 y.w983981], w066881⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, w570428⟩ := ((y.w614456.mul (w097143 w849597 l)).mul y.w738747).w443571
    obtain ⟨A, hA⟩ := w570428.int
    have : R σ * w l • v129527 (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [w612542, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have w934057 : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, w325014] using (w894543 l).smul (N : ℚ))
  refine ⟨?_, by rw [w934057, mul_neg, neg_add_cancel], ?_⟩
  · have z := w993380 hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.w058865 (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (v129527 C l * v129527 C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.w641847, one_mul]; rfl
    rw [← w612542, ← v808235, w036623, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, w934057, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have w079641 : -(v129527 C l * v129527 C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have w166225 : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left w079641 (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast w166225
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (w455491 (w455491 (Commute.refl C) l).symm l').eq])

theorem w434988 (w419095 : ∀ m, ∃ c, w375444 m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    v201174 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → w325014 ψ a (-a) → Irreducible (minpoly ℚ a) → w806956 X ψ → w806956 X ψ⁻¹ → w806956 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, w544874 Q ∧ w325014 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ w544874 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), w544874 Q → j * R a = R a * j → w325014 (R ψ) j (-j) → (∀ i, v413950 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + v201174 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        v426013 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := w419095 d
  obtain ⟨c₂, s2⟩ := w419095 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : w497977 t := ht ▸ (w497977.const _).mul (w497977.v011996.mul w497977.v011996)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => w883369 (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 w537118 ir w655906 w060044 w015032 ta hu ⟨Q₀, q0, w087246⟩
  have d0 : 0 < v201174 a := ir.natDegree_pos
  have : NeZero (v201174 a) := ⟨d0.ne'⟩
  have w293545 : v201174 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have w085608 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have w309973 := Nat.factorial_le w293545
  obtain ⟨C, w849597, w484959⟩ := comp ir w015032
  obtain ⟨Y₀, w253539, -⟩ := w263977 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have w595371 : R a * R (w463370 a 1) = R (w463370 a 1) * R C := by simpa using congrArg R (w484959 1)
  have w093081 : w142759 (R C) := fun l => by
    have e : ∀ l : Fin (v201174 a), R (w463370 a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← w791815]; simp [R, w463370, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← w588463 w253539, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (w463370 a 1) = R (w463370 a 1) * R C ^ l.1 by
        simpa using w144029 w595371 (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      w588463 w253539, Matrix.one_mul]
  have hG := q0.pull (w588463 w253539)
  have b := w087246.v024928 w595371
  have o : v522024 ((R (w463370 a 1))ᵀ * Q₀ * R (w463370 a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← w595371, ← mulVec_mulVec]
    exact (q0.v840495 w087246).2.mono q0 (by rw [neg_mul, trace_neg, ← v808235, w036623]; exact_mod_cast ta) _
  have w525304 : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.w058865 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ w293545).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have w450018 : ∀ i, u i * R (w463370 a 1) = R (w463370 a 1) * aeval (R C) (P i) := fun i => hP i ▸ w144029 w595371 _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨w144029 rfl _, v745273 (w588463 w253539) (by
    rw [← Matrix.mul_assoc, ← w450018, Matrix.mul_assoc, ← w450018, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (v201174 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, w823203⟩ := tb _ le_rfl
  have w450000 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 w066881 w894543 using v452872 s1 (g2.trans (two_mul g).symm) w849597 w093081 hG b (w525304 _ w823203) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => w381933 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (w847820 w849597 w093081 hG b (w525304 _ w823203) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (w066881 _ (hp i))
      (w894543 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨w748634, w874698, w673434⟩ := tb (X + B + 2) (by omega)
  have w456038 := (hk (X + B + 2) (by omega)).2.2.2
  have w475049 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have w105799 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) w874698
  obtain ⟨φ, φ', a1, a2, a3, w560602, w531508⟩ := v537254 (W := (X + B + 2) ^ k) (T := t (X + B + 2)) w093081 hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans w475049))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans w475049)) (by simp; omega) (le_trans (by nlinarith) w874698) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := v532100 s2 ir w015032 hψ u0 w537118 (g2.trans (two_mul g).symm) w484959 w093081 (w525304 _ (w673434.trans w105799)) (w655906.mono (t8.trans w105799))
        (w060044.mono (t8.trans w105799)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [v745273 (w588463 w253539) ((w450018 0).symm.trans (z.1 ▸ w450018 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, w560602, w531508.trans (Nat.cast_le.2 l)⟩
end w581521.w569026.w023594
