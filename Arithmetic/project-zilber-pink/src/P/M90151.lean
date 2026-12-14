import P.M55320
import P.M66556
import P.M91826
import P.M65558
import P.M63997

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w340244
open MvPolynomial v511044
open w810138.F
theorem w949852 (e : ℕ) : w399838.v683949.w188519 e (e.factorial + 3 * e + 4) := by
  refine fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using w669487.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have w747348 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := w450358 (v113546 (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (w669487.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine w826404 (w787654 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.w220534 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)
end w581521.w209888.w340244
namespace w581521.w209888.w119390
open MvPolynomial hiding funext
open Finset Filter Topology
theorem w949445 (e : ℕ) : True ∧ w399838.v683949.w212635 e (2 * e + 3) := ⟨trivial, fun κ x P h1 h2 h3 => by_contra fun p0 => by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 (mt (w368697 fun (μ : P.support) (ν : Fin e → Fin (κ + 1)) =>
    ∏ i, ((ν i : ℕ) : ℂ) ^ μ.1 i).1 fun ⟨c, c0, z⟩ => c0 (funext fun μ => by
      have := w746703 (P := ∑ μ : P.support, monomial μ.1 (c μ)) (totalDegree_finsetSum_le fun μ _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree μ.2).trans h2)) fun ν => by
          simpa [eval_monomial, Finsupp.prod_fintype] using congrFun z ν
      simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff μ.1) this))
  have z := (w368697 fun (μ : P.support) ν => ∏ i, x ν i ^ μ.1 i).2 ⟨fun μ => P.coeff μ, fun w =>
    (support_nonempty.2 p0).elim fun μ a => mem_support_iff.1 a (congrFun w ⟨μ, a⟩), funext fun ν =>
      (Finset.sum_apply _ _ _).trans ((sum_coe_sort P.support fun μ => P.coeff μ * ∏ i, x ν i ^ μ i).trans
        ((eval_eq' _ _).symm.trans (h3 ν)))⟩ f
  have l : 1 ≤ ‖(Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det‖ := by
    have c : (Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det =
        ((Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℤ) ^ μ.1 i).det : ℤ) :=
      Eq.trans (congrArg _ (Matrix.ext fun _ _ => by simp)) ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at hf ⊢
    rw [Complex.norm_intCast]
    exact Int.cast_one.symm.trans_le ((Int.cast_le.2 (Int.one_le_abs (Int.cast_ne_zero.1 hf))).trans_eq Int.cast_abs)
  have w873955 : Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have b : ∀ ν i, w625294 (κ + 1) (Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3))) 1 (x ν i) (ν i : ℕ) := fun ν i => by
    have : ‖((ν i : ℕ) : ℂ)‖ ≤ κ := (Complex.norm_natCast _).trans_le (Nat.cast_le.2 (ν i).is_le)
    rw [w625294, pow_one, Nat.cast_one, one_mul]
    exact ⟨(norm_le_insert' _ _).trans (add_le_add this ((h1 ν i).trans w873955)), this.trans (le_add_of_nonneg_right zero_le_one),
      (h1 ν i).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left κ.cast_nonneg))⟩
  rw [← norm_neg, ← zero_sub, ← z, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib] at l
  replace l := l.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s _ => le_of_eq_of_le (by
    rw [← mul_sub, norm_mul]
    rcases Int.units_eq_one_or s.sign with w | w <;> simp [w])
    (w625294.v227210 univ fun μ : P.support => w625294.v227210 univ fun i => (b (f (s μ)) i).pow (μ.1 i)).2.2))
  have N := (w919638 h2).trans (Nat.pow_le_pow_left (κ + 1).le_succ _)
  have n := sum_le_card_nsmul univ _ κ fun (μ : P.support) _ => w242273 h2 μ.2
  rw [card_univ, Fintype.card_coe, smul_eq_mul] at n
  rw [card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at l
  rw [Fintype.card_fin] at N
  generalize P.support.card = M, ∑ μ : P.support, ∑ i, μ.1 i = k at l n N
  have := w089393 ((κ + 2) ^ (2 * e + 3))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_ofNat] at this
  replace l : 2 ^ (κ + 2) ^ (2 * e + 3) ≤ M.factorial * (k * (κ + 1) ^ k) := by exact_mod_cast this.trans l
  replace l := l.trans (Nat.mul_le_mul (M.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le M))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul', sq] at l
  have p : 1 ≤ (κ + 1).succ ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change _ ≤ (κ + 2) ^ e at p N
  generalize (κ + 2) ^ e = A at *
  have a1 := Nat.mul_le_mul N N
  have a2 := Nat.mul_le_mul_left (κ + 2) (n.trans (Nat.mul_le_mul_right κ (N.trans (Nat.le_mul_self A))))
  have a3 := Nat.mul_le_mul p p
  generalize A * A = A' at *
  nlinarith [Nat.zero_le (A' * κ), Nat.zero_le (A' * κ ^ 2), Nat.zero_le (A' * κ ^ 3)]⟩
theorem w539459 (e : ℕ) : True ∧ w399838.v683949.w254755 e (e + 4) := ⟨trivial, fun A l φ u a κ B P h1 h2 p0 h3 _ h4 h5 => by
  obtain ⟨ν, hν⟩ := not_forall.1 (mt (w746703 h3) p0)
  obtain ⟨G, ev, co⟩ := w435584 P fun i => ν (some i)
  have w400965 : G ≠ 0 := fun w => hν (by
    rw [show (fun o => ((ν o : ℕ) : ℂ)) = fun o => o.elim ((ν none : ℕ) : ℂ) ((1 : ℂ) • fun i => ((ν (some i) : ℕ) : ℂ)) from
      funext fun o => by cases o <;> simp, ← ev, w, Polynomial.eval₂_zero])
  have w627172 : Tendsto (fun s : ℂ => s • fun i => ((ν (some i) : ℕ) : ℂ)) (𝓝 0) (l.map u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ _)).mono_right h2
  obtain ⟨k, w450000, w456038⟩ := w933928 w400965 (a := a) fun p c => by
    filter_upwards [w627172 (image_mem_map ((h1.eventually c).and h5))] with s w
    obtain ⟨y, w223984, y2⟩ := w
    exact ⟨φ y, w223984.1, by rw [ev, ← show u y = s • _ from y2]; exact w223984.2⟩
  refine ⟨_, Polynomial.leadingCoeff_ne_zero.2 w450000, fun b c => (w482369
    (B := P.support.card * (Real.exp B * ((κ + 1) ^ κ : ℕ))) w450000 w456038 (fun j => ?_) b c).imp_right fun w s => (w s).trans ?_⟩
  · obtain ⟨T, t, w⟩ := co k j
    rw [w]
    refine ⟨IsIntegral.sum _ fun μ _ => (h4 μ).1.mul (isIntegral_natCast _), fun s => ?_⟩
    rw [map_sum]
    refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (Real.exp B * ((κ + 1) ^ κ : ℕ)) fun μ m => ?_)).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card t)) (by positivity)))
    rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((h4 μ).2 s) (Nat.cast_le.2 ?_) (Nat.cast_nonneg _) (Real.exp_pos B).le
    have := w242273 h3 (t m)
    rw [Fintype.sum_option] at this
    refine le_trans ?_ (Nat.pow_le_pow_right κ.succ_pos ((Nat.le_add_left _ _).trans this))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (ν (some i)).2.le _
  have N := w919638 h3
  rw [Fintype.card_option, Fintype.card_fin] at N
  have := (Nat.cast_le.2 (w861536 N)).trans (w089393 ((κ + 2) ^ (e + 4)))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [Real.exp_add, mul_left_comm _ (Real.exp B), mul_left_comm _ (Real.exp B)]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos B).le⟩
end w581521.w209888.w119390
namespace w581521.w209888.w119390
open NumberField Height Finset
open Module (finrank)
open scoped IntermediateField
theorem w704850 (r : ℕ) : True ∧ w399838.v683949.w373791 r (r + 2) := ⟨trivial, fun k x B f w858269 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact w161048 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have w109557 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg w109557 w858269]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (w914569 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))⟩
end w581521.w209888.w119390
namespace w581521.w209888.w771673
open MvPolynomial hiding funext
open Matrix Complex w581521.Z.v080436 w581521.w240050.K
open w581521.w234091 (w912113 w303234 w014140)
open w581521.w964983 (w731612)
open w581521.w964983.P (w963817 v834731)
open w581521.v783488 (w122178)
open w581521.w240050 (v276258)
open w581521.W (v200799)
open w581521.H (v481252)
open w810138.F (w357546)
theorem w292877 (cn : w731612) (ch : v783488.w832119) (w007793 : w584708) (ad : w760297) (dg : w969794) (ind : w226838) (w925231 : w006228) (al : w655437) (w924829 : F.w311857)
    (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) (n s : ℕ) :
    w399838.v683949.w531565 n s (n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2))) := by
  refine fun D w r z Δ N M m x δ nn E M0 w269440 h inj => ?_
  classical
  obtain ⟨c, -⟩ := ch D
  have w654583 := (dvd_mul_right 3 _).trans w269440
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  have I := fun i j => w971319 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, w622489 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ w935529 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.w499190 M, ∃ β ∈ D.w499190 3, δ i j * w430843 γ = w430843 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := w358394 (I i j) ⟨_, a1 i j⟩ (a2 i j) w269440 (w751940 g)
    obtain ⟨β, w747348, w583709⟩ := w728312 (w846888 (w846888 (I i j) (w287438 g)) (w886663 (I i j))) s1 s2
    exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I i j))]⟩
  have am := fun i => w500940 (I i) (h i).1 fun j => ((h i).2 j).2.2
  have w382937 := fun i => w565700 (I i) (l i) al w303567 p2 M0 w654583 b (h i).1 fun j => ((h i).2 j).2.2
  have w293545 := fun i => (al D M _ θ 𝒯 M0 w654583 b _ _ (L.w115923 (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 w654583 b ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  rw [show w059429 (D.w499190 M) (D.v460018 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact w308752 g n.1)
    fun y n => w884074 ⟨n, L.w889875⟩] at t1 t2
  have de : D.w457948 ⊤ D.y₀ = W.v426578 D := by rw [w063846.w457948, inf_eq_right.2 fun _ _ => L.w889875]; rfl
  have w388209 : ∀ i e, v593690 (v208596 D (D.w499190 M)) (⋃₀ {W | w810138.F.dim D.X (w357546 θ) W = e ∧ Maximal (fun W => w810138.F.w989219 D.X (w357546 θ) W ∧ W ⊆ w381933 (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.w457948 ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := w848087 (I i) (l i) cn c E w654583
    rw [← v, ← t2]
    refine w007793 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) w579066 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.w030417 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, w618240 (w912113 w654583) (E.w357546 a), a0⟩
  choose d C _ d1 d2 _ using fun i => w592189 dg ind w924829 E ⟨M0, w654583, le_rfl, w912113 w654583⟩ (L.w115923 (am i)) fun k =>
    w322209 (w388209 i _ k) subset_rfl (fun y n => ⟨_, ⟨w293545 i, w382937 i⟩, w884074 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have w042049 : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.w457948 (w647417 (δ i)) (x i),
    Nat.lt_succ_of_le (w914503.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (w042049 _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have w954871 : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → w381933 (δ i') ⊆ w381933 (δ i) :=
    fun i i' e => w300765 fun j => by
      obtain ⟨S, s1, s2⟩ := w670186.1 (w234091.w825642 w269440 (w014140.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := w772506 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, w747348, w583709⟩ := w728312 (M := 3) (w846888 (I i j) (w886663 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (w823828 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I i' j))]⟩
  have k : ∀ i, _ → D.w457948 (w647417 (δ i)) (x i) = D.w457948 (w647417 (δ i₀)) (x i₀) ∧ w381933 (δ i) = w381933 (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (w954871 _ _ u.1.symm).antisymm (w954871 _ _ u.1)⟩
  refine (v453658 (w := w) (C := C) ad G _ (fun i u => ?_) (w388209 i₀ (D.w457948 (w647417 (δ i₀)) (x i₀)))
    (W := fun i => w059429 (D.w499190 M) (D.v460018 (w647417 (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(w382937 i).1.1, Set.subset_sUnion_of_mem ⟨(w293545 i).trans e1, e2 ▸ w382937 i⟩, fun j v le => inj (le.antisymm ((w382937 i).2
      ⟨(w382937 j).1.1, (w382937 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (w884074 n)⟩
  · have w448475 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left w448475 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (w914503.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (w914503.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (w042049 _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (w914503.trans nn) 2)))
theorem w483734 (cn : w731612) (ch : v783488.w832119) (w007793 : w584708) (ad : w760297) (dg : w969794) (ind : w226838) (w925231 : w006228) (al : w655437) (w924829 : F.w311857)
    (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) : w399838.v683949.w021657 := fun e =>
  ⟨w340244.w949852 e, (w119390.w949445 e).2, (w119390.w539459 e).2, (w119390.w704850 e).2, w292877 cn ch w007793 ad dg ind w925231 al w924829 w303567 p2 e⟩
end w581521.w209888.w771673
