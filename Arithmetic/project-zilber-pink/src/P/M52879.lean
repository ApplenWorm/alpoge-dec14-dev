import P.M23460

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
open W (w467740)
open w810138.w645496.T (w798397 w009280)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {B₀ : w196953 D.L D.y₀}
  {T : ℝ} {σ : w300491 g}

abbrev w912599 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem w722376 {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem w050498 (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem w123882 (e : P * P' = 1) {M : Matrix ι d ℂ} : w977481 P * (w977481 P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem w314679 (s : w943200 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    w023567 T' 4 ((2 * d ^ 2 : ℂ) • (w977481 P' * w804872 H * w977481 P)) ∧ w023567 T' 4 ((2 * d ^ 2 : ℂ) • (w977481 P' * w415392 H * w977481 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : w023567 T' 1 _ := fun i j => W.w249835.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : w977481 P * w977481 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → w023567 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    w081924 t (d2.mul t c d2 i j) (w974735 t (v387158 t (hint n h) (d2 i j)))
  rw [← w667727 e', ← w593613 e']
  generalize w977481 P' * H * w977481 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [w804872]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [w415392]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem w676138 {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : w804872 H = F * ((L * F)⁻¹ * L)) (s : w943200 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ w932335 v888293.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      w023567 T' 4 (w977481 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := w314679 s e
  obtain ⟨I, hI⟩ := w270753 (L := L * w977481 P) (F := w977481 P' * F) (by rwa [Matrix.mul_assoc, w123882 e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * w977481 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (w804872 H * w977481 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * w977481 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' w456038 w475049 w303567 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((w324236 s.1).mul (w202140 _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (w977481 P') (w804872 H) (w977481 P) ▸ (k T' w456038 w475049 w303567).1 :) i (I j)
theorem w023567.w912599 {k : ℕ} {G : Matrix ι d ℂ} (h : w023567 T k (w977481 P' * G)) (e : P * P' = 1) : w932335 w912599 G :=
  w123882 (M := G) e ▸ (w202140 _ P).mul fun i j => (h i j).1
theorem v908891 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : w023567 T 4 (w977481 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : w023567 T 6 (M * w977481 P)) : w134706 (T ^ 10) (M * G).det := by
  rw [← w123882 (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem w956829 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : w023567 T 4 (w977481 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : w134706 (T ^ 19) (Gᴴ * w977481 K * G).det :=
  w974735 t (v908891 t c c' p h (by
    convert h.w130284.mul t c (w023567.up t (M := w977481 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, w810138.w994896.w425287, ← w219200, ← conjTranspose_mul, w123882 p, Matrix.mul_assoc]))
end
theorem w703434 : w977481 (w825663 D.L ℤ) = w825663 D.L ℂ := rfl
theorem v515891 (h : σ ∈ w499241 g) (δ : w810138.w467740 g) (b : ∀ i j, |w040329 (w810138.v089970 δ.1 σ) i j| ≤ T) (i : w613553 g) :
    |(w163463 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * w040329 σ) *ᵥ (w163463 δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * w040329 σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (w163463 δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨w630743, w367541, w030712, -⟩ := (w550940 g).1 σ h
  replace w367541 : _ = _ := w367541
  have e := congrArg w163463 (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [w798397, w798397, show w163463 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(w163463 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * w040329 σ) *ᵥ (w163463 δ⁻¹.1)ᵀ i| ≤ T := by
    change |(w163463 δ⁻¹.1ᵀ * (J (Fin g) ℝ * w040329 σ * w163463 δ⁻¹.1)) i i| ≤ T
    rw [show w163463 δ⁻¹.1ᵀ * (J (Fin g) ℝ * w040329 σ * w163463 δ⁻¹.1) = J (Fin g) ℝ * w040329 (w810138.v089970 δ.1 σ) by
      rw [w810138.w645496.T.w982188 w465531 δ h]
      linear_combination (norm := noncomm_ring) (e * w163463 δ.1 - w163463 δ⁻¹.1ᵀ * J (Fin g) ℝ * w009280 δ) * w040329 σ * w163463 δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := w722376 w030712.posSemidef s (w040329 σ *ᵥ (w163463 δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (w040329 σ), ← dotProduct_mulVec, mulVec_mulVec, w810138.w814766, neg_mul, mul_assoc, w630743, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left w367541, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem w314845 (σ : w300491 g) (δ : w810138.w467740 g) : ∃ I, w603763 σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  w270753 (L := w805591 σ * w977481 δ⁻¹.1) (F := w977481 δ.1 * fromRows (1 : w300491 g) (0 : w300491 g)) (by
    rw [Matrix.mul_assoc, w123882 (w810138.w645496.T.v135646 δ), w805591, fromCols_mul_fromRows]; simp)
theorem w518041 (h : w775528 D l r τ B q) {m V R} (z : w873665 l r m V R) (hx : x ∈ w409063 D (w093127 l)) {P δ} (k : w457959 D τ x T P δ)
    (s : w943200 T P.1 P⁻¹.1 (v926915 D.L (v337716 x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (w823203 : B + q ≤ T) : ∃ Ξ : w427199 D.n ℂ,
      (∀ ξ, (v714144 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : w295602 D.n ℕ, w932335 w912599 (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, w023567 T 8 (w977481 δ.1 * w830936 r (Ξᵀ i) * w977481 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := w314679 s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : w977481 V * (w977481 P.1 * ((2 * d ^ 2 : ℂ) • (w977481 P⁻¹.1 * w415392 (v926915 D.L (v337716 x)) * w977481 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + v714144 l) * D.pm x * w977481 P.1) := by
    rw [mul_smul_comm, mul_assoc, w123882 P.mul_inv, ← w992889, ← w810138.w994896.w779682 V, show w810138.w994896.w093127 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + v714144 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (w977481 P⁻¹.1 * w415392 (v926915 D.L (v337716 x)) * w977481 P.1) = Y at a e
  have c := (v258651 h).pm (m := D.mem) (m' := D.mem) x
  have w079641 := (v258651 h).w382967
  have w399631 := w628068 (w915505 hx.1)
  rw [hx.2, A.Is.w343873] at c
  refine ⟨(2 * m : ℂ) • (w977481 V * (w977481 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • w977481 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (w977481 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) w079641 * D.pm x * w977481 P.1
    · linear_combination (norm := noncomm_ring) (w399631 + c * v714144 l * D.pm x + v714144 l * D.pm x * w079641 * D.pm x + v714144 l * w399631) * w977481 P.1
  · have w223984 : w932335 w912599 (ad D.L ℂ (((m : ℂ) • (w977481 V * (w977481 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((w202140 w912599 V).mul ((w202140 _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, w063846.e2, w758509]
    generalize ad D.L ℂ _ = X at w223984
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = w977481 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (w202140 _ 1 i j) (add_mem (w223984 i j) (w223984 i j))) (add_mem (w223984.mul w223984 i j) (w223984.mul w223984 i j))
  · have y2 : w977481 δ.1 * w830936 r (((2 * m : ℂ) • (w977481 V * (w977481 P.1 * Y)))ᵀ i) * w977481 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • w977481 (δ.1 * w744206 R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (w977481 V * (w977481 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • v337716 ((m : ℝ) • w283547 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [w810138.w994896.w899086, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [v337716, w283547, w729349, w684624, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← w143211, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← w810138.w994896.w779682 (w744206 _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine w974735 t (v648556 t (by simpa using t1) fun j =>
      v387158 t (v387158 t (w974735 t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (w697016 t ?_)))
    obtain ⟨f1, f2⟩ := z.v062926 h hx (P.1ᵀ j)
    obtain ⟨w207706, w816711⟩ := z.v558972 h hx f1
    have := k.hA _ w207706 u v
    have n0 := w477217 hx.1 (w283547 (P.1ᵀ j))
    have n1 := w477217 hx.1 (w283547 (V *ᵥ P.1ᵀ j))
    rw [← w798397, ← w798397] at this
    refine this.trans (le_trans ?_ (w487574 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine w816711.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem w775860 (k : w738794) (w293067 : w810138.w883958) : w535580 := fun nu w398810 w652651 w456816 w292208 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := w573453 w293067 nu w398810 w652651 sp n g q
  obtain ⟨c₂, st⟩ := w481204 w456816 w292208 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, w694113⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 w456038 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (w409063 D (w093127 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := w839649 h hB k a C0 e
  obtain ⟨x, hx, Z, w970999, w986635⟩ := st D l r τ B n1 s1 w456038 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 w456038 h
  have g2 := fun y hy => w832667 (w199037 (τ y)) (τ y) ▸ w073868 (v458770 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx w986635
  obtain ⟨U', w479562, w179229, w345149⟩ := w676138 (w332387 hB hx.1).1 ((w957593 D x).symm.trans (w332387 hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', w565384, w570230, w693508⟩ := w676138 (g2 x hx) (w592602 (v458770 h hx)) s2' (w810138.w645496.T.v135646 δ')
  have c0 : ∀ y ∈ w409063 D (w093127 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 w579066 => by
    simp [(P.2 y hy).1, u0, w579066]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx w479562 w565384), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ w409063 D (w093127 l) := ⟨s.1.1, f⟩
  have w079641 : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := w970999.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have w166225 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, w823203⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, w780697⟩ := w676138 (w332387 hB hy.1).1 ((w957593 D y).symm.trans (w332387 hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, w579066, w247127, w187560⟩ := w676138 (g2 y hy) (w592602 (v458770 h hy)) s2 (w810138.w645496.T.v135646 δ)
  have d1 := w166225 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := w166225 (Fintype.card (w613553 g)) (by simp; omega)
  have d3 := w166225 (w293545 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have w485701 := w166225 g (by omega)
  replace w780697 := w780697 _ le_rfl t d1
  replace w345149 := w345149 _ w079641 t d1
  replace w187560 := w187560 _ le_rfl t d2
  replace w693508 := w693508 _ w079641 t d2
  replace k' := k'.mono (by positivity) w079641
  obtain ⟨Ξ, x1, w838305, w862646⟩ := w518041 h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨w747348, w583709, w462446⟩ => ⟨w747348, w583709.trans w079641, fun i j =>
    w581521.W.w249835.mono (w462446 i j) (by rwa [pow_one, pow_one])⟩⟩ t (w166225 _ (by omega)) t2 w823203
  have w605533 : ∀ x ∈ w409063 D (w093127 l), ∀ y ∈ w409063 D (w093127 l), ∀ ξ, v714144 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : w427199 (w293545 D.L D.y₀) ℂ) (W : w300491 g)
      (U' : w427199 (w293545 D.L D.y₀) ℂ) (W' : w300491 g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((v795964 D B₀ y * U)ᴴ * w977481 (w825663 D.L ℤ) * (D.e2 ξ * (v795964 D B₀ x * U'))).det ^ p =
      C * ((w073643 (τ y) * W)ᴴ * w977481 (J (Fin g) ℤ) * ((1 + w830936 r ξ) * (w073643 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [w050498, w050498, w273401, w703434, (w183838 (v458770 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [w063846.e2, w611040]
  have p0 := fun y hy => w605533 y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have w563259 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), w932335 v888293.toSubring G →
    w932335 v888293.toSubring G' → (Gᴴ * w977481 K * G').det ∈ v888293 := fun K a b => w932335.det ((w932335.mul (fun i j => w816161 (a j i)) (w202140 _ K)).mul b)
  have w603843 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := w050498 F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have w292208 : ∀ x ∈ w409063 D (w093127 l), ∀ y ∈ w409063 D (w093127 l), ((w073643 (τ y))ᴴ * w977481 (J (Fin g) ℤ) * w073643 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [w273401, (w183838 (v458770 h hy).1).1, w832667]; exact w688940 h hx hy
  have w091031 : ∀ y ∈ D.X, ∀ u v, w770535 D y (w283547 u) ≤ T₁ → w770535 D y (w283547 v) ≤ T₁ → |((u ⬝ᵥ w825663 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    w697016 t ((w668994 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (w023054 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (w477217 hy _)))
  have w555825 : ∀ δ : w810138.w467740 g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have w986238 : ∀ a, w977481 δ'.1 * (w073643 (τ x) * W') + ∑ k, a k • (w977481 δ'.1 * w830936 r (Ξᵀ k) * w977481 δ'⁻¹.1 * (w977481 δ'.1 * (w073643 (τ x) * W'))) =
      w977481 δ'.1 * ((1 + w830936 r (Ξ *ᵥ a)) * (w073643 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, w123882 (w810138.w645496.T.v135646 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, w531433, w644158⟩ := v479796 t (w166225 _ (by simp; omega)) (k := 15) (x := w044709 (w977481 δ'.1 * (w073643 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => w044709 (w977481 δ'.1 * ((1 + w830936 r (Ξ *ᵥ fun i => (a i : ℕ))) * (w073643 (τ x) * W'))))
    (fun a I => w023567.det t w485701 fun i j => by
      rw [← w986238, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact w081924 t (w974735 t (w693508 _ _)) (v648556 t d1 fun k => v387158 t (w974735 t (hint (k := 1) (a k : ℕ) (by
        simpa using w166225 (a k) (by have := (a k).2; simp at this; omega)))) ((w862646 k).mul t d2 (w693508.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (v111333 h hy hx)
      obtain ⟨Y, w223984, y2⟩ := w754151 h hy hx
      have w253539 : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact w073868 (v458770 h hx))) w565384
      rw [← mul_nonsing_inv_cancel_left _ W w253539.isUnit, ← Matrix.mul_assoc (w073643 _), ← Matrix.mul_assoc (w073643 _), ← w223984, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (w977481 _), w811094]
      simp only [← w986238]
      exact Submodule.smul_mem _ _ (w623496 _ _ _))
    fun I => w932335.det (S := w912599) fun i j => (w202140 _ _).mul (w187560.w912599 (w810138.w645496.T.v135646 δ)) _ _
  obtain ⟨E, w465394, w926895, E2⟩ := v455516 t (w166225 p (by omega)) (w166225 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 w579066) (c0 x hx w479562 w565384)
    ⟨w956829 t d1 d3 P₁.mul_inv w780697 fun i j => w091031 y hy.1 _ _ (k₁.hP i) (k₁.hP j), w603843 (w332387 hB hy.1).1 u0 u0, w563259 _ u1 u1⟩
    ⟨w956829 t d2 w485701 (w810138.w645496.T.v135646 δ) w187560 (w555825 _), w563259 _ w247127 w247127⟩
    (w956829 t d1 d3 P'.mul_inv w345149 fun i j => w091031 x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨w956829 t d2 w485701 (w810138.w645496.T.v135646 δ') w693508 (w555825 _), w603843 (w292208 x hx x hx) w565384 w565384⟩ ⟨w531433, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' w479562 w479562)
    (fun a => ⟨w605533 x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 w479562, w932335.det (S := w912599) ((w932335.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (w780697.w912599 P₁.mul_inv j i)) (w202140 _ _)).mul ((w838305 _).mul (w345149.w912599 P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨w563259 _ u1 w179229, w563259 _ w247127 w570230, w603843 (w292208 x hx y hy) w579066 w565384⟩) fun s hs => by
      have := w644158 (s • fun I => ∏ j, ((w073643 (τ y) * W)ᴴ * w977481 (J (Fin g) ℤ) * w977481 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← w711187, Matrix.mul_assoc _ (w977481 δ'⁻¹.1), w123882 (w810138.w645496.T.v135646 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := w314845 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (w487574 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (v515891 (v458770 h hy) δ k₁.w513829 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero w465394 (pow_ne_zero _ w579066), ?_⟩
  rintro (S | S) <;> refine w581521.W.w249835.mono ?_ fin
  · convert v387158 t E2 (w974735 t (w462571 t (w166225 p (by omega)) (v908891 t d1 d3 P₁.mul_inv w780697 (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * w825663 D.L ℂ)
      fun i j => w974735 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, w794211, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (w091031 y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, w825663, w810138.w994896.w899086]
  · convert v387158 t w926895 (w974735 t (w462571 t (w166225 b (by omega)) (v908891 t d2 w485701 (w810138.w645496.T.v135646 δ) w187560
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => w974735 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, w603763, ← Matrix.mul_assoc, det_mul _ W, ← (w183838 (v458770 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (v515891 (v458770 h hy) δ k₁.w513829 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, w163463, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← w273401, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, w810138.w994896.w899086, -Fintype.sum_sum_type]

end w581521.w926680.R
