import P.M51058
import P.M39453

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R.H
export w581521.w643685 (w134706 v413262 w194740 w457180 w433464 w007594 w212028 w809348 v593690)
open Matrix Complex IntermediateField
open w643685.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem w059129 {B : ℝ} (h : w134706 B x) : w134706 B (star x) := w643685.P.star h
theorem w659326 [Fintype a] {B B' : ℝ} (f : a → ℂ) (h : ∀ i, w134706 B (f i)) (hc : (Fintype.card a : ℝ) ≤ Real.exp B') :
    w134706 (B' + B) (∑ i, f i) := by simpa using v957874 .univ 1 f (fun i _ => h i) (by simpa using hc)
def w023567 (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, w134706 (T ^ k) (M i j)
theorem w023567.w130284 {M : Matrix a b ℂ} (h : w023567 T k M) : w023567 T k Mᴴ := fun _ _ => w059129 (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : w134706 (T ^ k) n := int n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem w974735 (h : w134706 (T ^ k) x) (l : k ≤ k' := by omega) : w134706 (T ^ k') x := mono h (w487574 t l)
theorem w023567.up {M : Matrix a b ℂ} (h : w023567 T k M) (l : k ≤ k' := by omega) : w023567 T k' M := fun _ _ => w974735 t (h _ _) l
theorem v387158 (h : w134706 (T ^ k) x) (h' : w134706 (T ^ k) y) : w134706 (T ^ (k + 1)) (x * y) := mono (mul h h') (v638756 t k)
theorem w462571 {p : ℕ} (l : p ≤ T) (h : w134706 (T ^ k) x) : w134706 (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem v648556 [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, w134706 (T ^ (k + 1)) (f i)) : w134706 (T ^ (k + 2)) (∑ i, f i) :=
  mono (w659326 (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (v638756 t _)
theorem w081924 (h : w134706 (T ^ (k + 1)) x) (h' : w134706 (T ^ (k + 1)) y) : w134706 (T ^ (k + 2)) (x + y) := by
  simpa using v648556 t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem w023567.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : w023567 T k M) (h' : w023567 T k N) :
    w023567 T (k + 2) (M * N) := fun _ _ => v648556 t l fun _ => v387158 t (h _ _) (h' _ _)
theorem w023567.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : w023567 T (k + 1) M) : w134706 (T ^ (k + 3)) M.det :=
  mono (w643685.P.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (v638756 t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem v479796 [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, w134706 (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, w134706 (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : w023567 T k (of f) := fun i j => show w134706 _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 w207706)).det_pos.ne',
    (m.mul t l m.w130284).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.w130284 _ _).1) ?_
  rw [adjugate_apply]
  refine w932335.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.w130284 _ _).1]
theorem v455516 {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (w090228 : c' ≠ 0)
    (h1 : w134706 (T ^ k) α ∧ α ≠ 0 ∧ α ∈ v888293) (h2 : w134706 (T ^ k) β ∧ β ∈ v888293) (h3 : w134706 (T ^ k) α') (h4 : w134706 (T ^ k) β' ∧ β' ≠ 0)
    (h5 : w134706 (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (w694113 : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (w033666 : f i₀ ∈ v888293 ∧ f' i₀ ∈ v888293 ∧ f' i₀ ≠ 0 ∧
      v593690 (Real.exp (T ^ k) - 1) (f i₀) ∧ v593690 (Real.exp (T ^ k) - 1) (f' i₀))
    (w574061 : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, w134706 (T ^ (k + 3)) e ∧ w134706 (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have w906271 := star_ne_zero.2 w090228
  have w247127 : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (w694113 i).1]; field_simp
  have w187560 : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have w850106 : c / c' ∈ v888293 := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q w033666.2.2.1)).2 (w247127 i₀)] at w187560
    exact w187560 ▸ div_mem (mul_mem (div_mem (pow_mem w033666.1 p) (pow_mem w033666.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have w392929 : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (w694113 i₀).2.pow p
      rwa [← w247127, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (w574061 s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, w247127]; exact (w694113 i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, w134706 (T ^ k) x → w134706 (T ^ k) y → w134706 (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    v387158 t (v387158 t (w462571 t lq h5.1) (w462571 t lp a)) (w974735 t (w462571 t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_, .inr ?_⟩
  · convert w392929.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * w187560
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, w429370 w850106, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
  have w747348 := one_le_pow₀ (n := k) (one_le_two.trans t)
  have w277002 := zero_le_one.trans w747348
  obtain ⟨L, l1, w079641⟩ := w643685.w359597 (x := Real.exp (T ^ k) - 1) .univ (f := ![d, β', β, f i₀, f' i₀]) fun i _ => by
    fin_cases i
    exacts [h5.1.v201174 w277002, h4.1.v201174 w277002, h2.1.v201174 w277002, w033666.2.2.2.1, w033666.2.2.2.2]
  replace w079641 := fun i => w079641 i (Finset.mem_univ i)
  refine ⟨L, l1.mono ((w643685.w100606 w277002 zero_le_four (by rw [Finset.card_fin]; push_cast; linarith [Real.add_one_le_exp 4])).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)), ?_⟩
  · rw [pow_add]; nlinarith [pow_le_pow_left₀ zero_le_two t 3]
  rw [(eq_div_iff (pow_ne_zero q w033666.2.2.1)).2 (w247127 i₀)] at w187560
  rw [show d ^ q * α ^ p * β' ^ q * (c / c') = d ^ q * β' ^ q * (c / c' * α ^ p) by ring, ← w187560]
  exact mul_mem (mul_mem (pow_mem (w079641 0) q) (pow_mem (w079641 1) q)) (mul_mem (div_mem (pow_mem (w079641 3) p) (pow_mem (w079641 4) q)) (pow_mem (w079641 2) q))
end
end w581521.w926680.R.H
namespace w581521.w926680.R.H
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open w964983.P (w350410 w911733 v201174 E v879687)
open v568754 (v795964)
open W (w467740)
open w581521.w926680.T (v185148)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}
  {σ : w300491 g} {T : ℝ} {B₀ : w196953 D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w943200 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := w932335 v888293.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ w023567 T 1 ((d : ℂ) • (w977481 P' * H * w977481 P))
end
theorem w223069 (sp : w194740) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (w163463 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (w163463 u)ᵀ * Q = -(Q * w163463 u)) →
    w943200 (T ^ c) P P' (I • v708981 A) := by
  obtain ⟨c₀, sp⟩ := w405995 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : w163463 P * w163463 P' = 1 := by rw [← w798397, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, w163463 ((P' * u * P).submatrix ε ε) = (w163463 P' * w163463 u * w163463 P).submatrix ε ε := fun u => by
    rw [← w798397, ← w798397]; rfl
  have w571971 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((w163463 P)ᴴ * Q * w163463 P).submatrix ε ε) ((w163463 P' * A * w163463 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine w571971 ?_
      linear_combination (norm := noncomm_ring) w163463 P' * (hA + A * e' * A * w163463 P * w163463 P' * A + A * A * e' * A) * w163463 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (w163463 P) ∘ₗ
      LinearMap.mulLeft ℝ (w163463 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine w571971 ?_
        linear_combination (norm := noncomm_ring) (w163463 P)ᵀ * ((hU u m).2.2 + (w163463 u)ᵀ * e2 * Q + Q * e' * w163463 u) * w163463 P)
  have w475049 : ∀ i j, (w977481 P' * I • v708981 A * w977481 P) i j = I * (w163463 P' * A * w163463 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← w810138.w994896.w779682, ← w810138.w994896.w779682,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (w487574 t (by omega))), fun i j => ?_⟩
  · convert ((w202140 _ P).mul (show w932335 v888293.toSubring _ from fun i j => (w475049 i j).symm ▸ w322003 (d2 _ _).2)).mul (w202140 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (w977481 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, w475049, pow_one]
    exact w643685.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((v185148 _ _ t).trans (w487574 t (by omega))))
theorem w573453 (w293067 : w810138.w883958) (nu : w181703) (w398810 : w264673) (w652651 : w047011) (sp : w194740) : w572055 fun c q D _ l r τ B => ∃ m V R, w873665 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ w409063 D (w093127 l), w467740 D Z y → ∃ P δ, w457959 D τ y T P δ ∧
      w943200 T P.1 P⁻¹.1 (v926915 D.L (v337716 y)) ∧ w943200 T δ⁻¹.1 δ.1 (I • v708981 (w040329 (τ y))) := fun n g q => by
  obtain ⟨c, w420966⟩ := w420966 w293067 w398810 n g q
  obtain ⟨c', tr⟩ := tor nu w652651 n
  obtain ⟨c₁, sp⟩ := w223069 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 w456038 h => ?_⟩
  obtain ⟨m, V, R, z, w420966⟩ := w420966 D l r τ B n1 s1 w456038 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, w823203, w748634⟩, w420966⟩ := w420966 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have w079641 := (pow_mul _ _ _).ge.trans ((w487574 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have w097175 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, w943200 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      w943200 T' P P' H := fun ⟨a, d, w747348, w583709, w462446⟩ => ⟨a, d, w747348, w583709.trans w079641, fun i j => w643685.P.mono (w462446 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, w748634.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, w420966⟩ := w420966 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 w823203 w420966.hP
  obtain ⟨U', u1, w780697⟩ := w252059 h z hy u t t2 w748634
  obtain ⟨w630743, -, w367541, -⟩ := (w550940 g).1 _ (v458770 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, w420966.mono (by linarith) l1, ?_, w097175 (sp _ _ _ U' _ _ _ (by simp) t' (w810138.w645496.T.v135646 δ) w367541
    (by rw [pow_three, w630743, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (w780697 A a).2.2.2, ?_⟩)⟩
  · rw [v926915, w108612]
    refine w097175 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (w396750 (w915505 hy.1)) (w915505 hy.1).1
      (Submodule.mem_comap (f := w447472 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (w158903 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, w560602⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (w074208 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (w420966.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (w487574 t (by nlinarith))
      rw [w454314, show (ad D.L ℤ a).map _ = _ from (w158903 a).symm]
      exact (cs _ _).1.trans (w023054 t a3 ((w420966.hP j).trans_eq (pow_one T).symm) (w477217 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact w776408 (by rw [w798397, w798397, ← w158903, ← w158903, ← sub_eq_zero, ← w343292, w560602 a' m', w611040])
    · have := w343292 (L := D.L) y (w283547 a)
      rw [a2, w611040] at this
      rw [← w158903, w581521.L.w814766, w178655]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (w825663 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        w003932 (L := D.L) (w283547 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := w420966.hA _ (w780697 A a).1 i j
    rw [← w798397, ← w798397, w415748 (v458770 h hy) (w780697 A a).1 (w780697 A a).2.1] at this
    exact w697016 t (this.trans ((mul_le_mul_of_nonneg_left (w780697 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (w487574 t (by omega)))))
  · have : _ = _ := (w780697 A a).1
    rw [w810138.w814766]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * w040329 (τ y) - J (Fin g) ℝ * (w780697 A a).2.1
end w581521.w926680.R.H
namespace w581521.w926680.R.H
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
open W (w467740)
open w810138.w645496.T (w798397 w009280)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {B₀ : w196953 D.L D.y₀}
  {T : ℝ} {σ : w300491 g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem w314679 (s : w943200 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    w023567 T' 4 ((2 * d ^ 2 : ℂ) • (w977481 P' * w804872 H * w977481 P)) ∧ w023567 T' 4 ((2 * d ^ 2 : ℂ) • (w977481 P' * w415392 H * w977481 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : w023567 T' 1 _ := fun i j => w643685.P.mono (d2 i j) (by rwa [pow_one, pow_one])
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
theorem w853293 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {Q Q' : Matrix ι ι ℤ} (p' : Q * Q' = 1)
    {G G' : Matrix ι (Fin e) ℂ} (h : w023567 T 4 (w977481 P' * G)) (h' : w023567 T 4 (w977481 Q' * G')) (K : Matrix ι ι ℤ) :
    v593690 (Real.exp (T ^ 19) - 1) (Gᴴ * w977481 K * G').det := by
  have t0 := zero_le_two.trans t
  obtain ⟨L, l1, w079641⟩ := w643685.w157693 (B' := T ^ 4) .univ (f := Sum.elim (fun x : ι × Fin e => star ((w977481 P' * G) x.1 x.2))
    fun x : ι × Fin e => (w977481 Q' * G') x.1 x.2) (fun x _ => x.rec (fun _ => w059129 (h _ _)) fun _ => h' _ _) (by positivity) (by positivity) (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [mul_le_mul c c' e.cast_nonneg t0, v638756 t 2, w487574 t (show 2 + 1 ≤ 4 by omega), w643685.w720762 (T ^ 4), sq T])
  refine ⟨L, l1.mono (sub_le_sub_right (Real.exp_le_exp.2 ((v638756 t 4).trans (w487574 t (by omega)))) 1), ?_⟩
  rw [← w123882 (M := G) p, ← w123882 (M := G') p', conjTranspose_mul]
  exact w932335.det (S := L.toSubring) (((w932335.mul (fun i j => w079641 (.inl (j, i)) (Finset.mem_univ _)) fun i j =>
    Set.mem_of_eq_of_mem (star_intCast (R := ℂ) (P j i)) (intCast_mem L.toSubring (P j i))).mul (w202140 _ K)).mul
      ((w202140 _ Q).mul fun i j => w079641 (.inr (i, j)) (Finset.mem_univ _)))
theorem w956829 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : w023567 T 4 (w977481 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : w134706 (T ^ 19) (Gᴴ * w977481 K * G).det :=
  w974735 t (v908891 t c c' p h (by
    convert h.w130284.mul t c (w023567.up t (M := w977481 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, w810138.w994896.w425287, ← w219200, ← conjTranspose_mul, w123882 p, Matrix.mul_assoc]))
end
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
theorem w775860 (k : w738794) (w293067 : w810138.w883958) : w181703 → w264673 → w047011 → w335350 → w797037 → w194740 → w381774 → w457180 := fun nu w398810 w652651 w456816 w292208 sp _ p b n g q => by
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
    w643685.P.mono (w462446 i j) (by rwa [pow_one, pow_one])⟩⟩ t (w166225 _ (by omega)) t2 w823203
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
      exact ⟨w563259 _ u1 w179229, w563259 _ w247127 w570230, w603843 (w292208 x hx y hy) w579066 w565384, w853293 t d1 d3 P₁.mul_inv P'.mul_inv w780697 w345149 _,
        w853293 t d2 w485701 (w810138.w645496.T.v135646 δ) (w810138.w645496.T.v135646 δ') w187560 w693508 _⟩) fun s hs => by
      have := w644158 (s • fun I => ∏ j, ((w073643 (τ y) * W)ᴴ * w977481 (J (Fin g) ℤ) * w977481 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← w711187, Matrix.mul_assoc _ (w977481 δ'⁻¹.1), w123882 (w810138.w645496.T.v135646 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := w314845 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (w487574 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (v515891 (v458770 h hy) δ k₁.w513829 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero w465394 (pow_ne_zero _ w579066), ?_⟩
  rintro (S | S) <;> refine w643685.P.mono ?_ fin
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
end w581521.w926680.R.H
namespace w581521.w926680.R.H
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
open w810138.w645496.T (w798397 up w351777)
open w581521.w926680.T (clear w946478 w345741)
variable {g : ℕ} {σ σ' : w300491 g}
theorem w456747 : w264673 → w381774 → w433464 → w007594 → w212028 := fun w398810 w321856 w525304 is g => by
  obtain ⟨M₀, m0, w525304⟩ := w525304 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, w525304⟩ := w525304 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, w321856⟩ := w321856 n g q
  obtain ⟨w319233, w398810⟩ := w398810 n
  obtain ⟨K, e1, e2, w694113⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * w319233 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * w319233, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, w207706⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 w864376 γ φ y n1 s1 w456038 hB h h' a f f' s i w271445 w001667 w320200 => ?_⟩
  have hy : y ∈ w409063 D (w093127 l) := ⟨s.1.1, f⟩
  have hy' : v089970 γ y ∈ w409063 D (w093127 l') := ⟨(w437244 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((w321856 D l r τ B n1 s1 w456038 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, w780697⟩ := U s
  obtain ⟨P, hP⟩ := (w398810 D B n1 s1 w456038 3 B y s.1).1
  obtain ⟨Λ, F, q₀, w674330, q0, w087246, w459173, w399631, w514551⟩ := w563042 (v458770 h hy) (v458770 h' hy') i
  have H := w525304 _ (v458770 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(w780697 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (w798397 _ _).symm.trans ((congrArg w163463 ((w780697 A' m').2.2 A m)).trans (w798397 _ _))) _ u1).eq,
      by exact_mod_cast (w780697 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (v458770 h hy) _ (v458770 h' hy') φ B _ Λ (by positivity) i w674330 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, w579078, ht'⟩ := w320200 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w838305 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have w862646 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have w023185 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact w487574 w838305 l
  obtain ⟨I, hI⟩ := w314845 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, w794211 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (w332387 hB hy.1).1
    rw [Matrix.mul_assoc, ← w123882 (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := w825663 D.L ℂ * v795964 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, w711187] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [w794211, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (v515891 (v458770 h hy) δ hδ (I j)).1.trans (w862646 _)
  have w := fun j => (hP (I' j)).trans ((w862646 _).trans (w023185 _ w694113))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (w023185 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (w454314 γ.1 (P.1ᵀ (I' j)))).trans (w959198 a y _)).trans_le (w j)⟩)
  have w560602 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (w514551 _).trans ((w023054 w838305 (pow_le_pow_left₀ w858269 (by linarith) 3) (v j) (abs_nonneg _)).trans (w023185 _ e2)) using 3 <;>
      simp only [w163463, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have w531508 : w794211 D B₀ (v089970 γ y) (γ.1 * P.1.submatrix id I') * D.w825404 (v930430 D γ) y = w794211 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := w295277 hB a hy.1
    rw [w794211, w794211, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, w029762,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (w825663 D.L ℂ),
      Matrix.mul_assoc _ _ (w977481 γ.1), show (w977481 γ.1)ᵀ * w825663 D.L ℂ * w977481 γ.1 = _ from w924887 (v905798 a)]
  have w825404 := w709742 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, w399631] at a1 a2 a3 w560602
  rw [← w531508] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := w838305.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (w860834 w838305 k).trans (w487574 w838305 l)
  have m₁ : ∀ {z}, w134706 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → w134706 (((B + 2) ^ L) ^ 1) z := fun z => w643685.P.mono z
    ((up w838305 (by positivity) (by push_cast; rfl) c₁).trans ((w487574 w838305 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => w462571 t (d b (by omega)) (w643685.P.mono (hs i) ((up w838305 (by positivity) ((add_le_add ((up w838305 (by positivity)
    (by push_cast; exact w862646 _) c₂).trans (w487574 w838305 (Nat.le_succ _))) (x1 _)).trans (v638756 w838305 _)) c₃).trans ((w487574 w838305 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ w825404) (mul_ne_zero w271445 (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * w794211 D B₀ (v089970 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * w603763 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, w579078, left_ne_zero_of_mul hI', hI, w459173, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert w974735 t (v387158 t (v387158 t (v387158 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (w462571 t (d b (by omega)) (w462571 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 w087246).trans ((x1 0).trans (w487574 w838305 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, w514042, Int.cast_natCast]
    ring
  · convert w974735 t (v387158 t (v387158 t (m₁ a1) (m₁ w560602)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, w514042, Pi.smul_apply, smul_eq_mul]
    ring
end w581521.w926680.R.H
