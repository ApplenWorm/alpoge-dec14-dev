module
public import P.M25128
public import P.M45959
public import P.M81211
import P.M08473

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w867012 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r := by
  unfold w783971
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem w135669 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w398150 {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem w166259 (hMin : w966790) (w027095 : w163691) (w878374 : w056969) (w720662 : w019573)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : w206100 F x y ≠ 0) (ha₀ : w206100 F 1 0 ≠ 0) (j : w689035 (r ^ 2 + 1)) :
    eval (w551180 r F x y) (w549034 F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (w551180 r F x y) (X (Sum.inl 2) - rename (w173391 (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : w551180 r F x y ∘ w173391 (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (w206100 F x y)
    · show eval (w551180 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (w027095 (w206100 F 1 0) y (w206100 F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (w348110 (w206100 F 1 0) y (w206100 F x y) : ℤ) * (w274711 (w206100 F 1 0) y (w206100 F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (w551180 r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (w720662 w878374 r (w206100 F 1 0) y (w206100 F x y) hr hm).1 j
    have hd' : ((w351046 r j (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (j : ℕ)) ∣ w206100 F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show w206100 F x y - (w351046 r j (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (j : ℕ) *
      (w206100 F x y / (w351046 r j (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem w981920 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ w859874 F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem w071941 : w510937 := by
  intro w967068 w816854 hS hY hE w512847 w234977 w878374 w027095 w720662 hMin d k r ν e h hd hν h5 w376869 hr w937202 he F hF ha₀
  have hW : v447140.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have w196031 : v999155 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, w785565, w105040⟩ := w967068 1 1 d F w196031
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [w206100])
    have w831488 := w981920 hF0
    have w262360 : 0 ≤ Real.log (w859874 F) := Real.log_nonneg w831488
    rw [max_eq_right w831488] at w785565
    have w181692 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast w376869
    push_cast at w181692
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine w785565.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right w181692 (by linarith : (0 : ℝ) ≤ 1 + Real.log (w859874 F)), mul_nonneg w579870 w262360,
      mul_nonneg (mul_nonneg w579870 w579870) w262360]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ w605702 hs hM w588167 hτ w551961 hτ1 hτ2
  have w430520 : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) w937202
  have w284538 : (d + ν + 2) ^ 3 ≤ k := by omega
  have w021406 : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast w430520
  have w729210 : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have w350140 : d < p := by nlinarith
  have w105227 : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have w527694 : ¬ (p : ℤ) ∣ x * y * w206100 F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, w076856, hB, w459112, w841855, w445462⟩ :=
    w816854 p d ν F x y hF (by omega) (by omega) w729210 (w105040 p hpf w105227 w350140) w527694
  have w152082 : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have w348608 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at w152082 ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 w459112
    w348608 w841855 w605702 hs hM w588167 hτ w551961 hτ1 hτ2
  obtain ⟨hP', w022361⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, w587222⟩ := Submodule.mem_inf.1 hP'
  have w248363 : P ∈ w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) 1 (k : ℝ) := w135669 w021406 hP1
  have w261715 : P ∈ w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    w135669 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left w152082 (by linarith)) _) w605702) w587222
  have w991531 : w859392 p 2 (r ^ 2 + 1) (w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      w783971 p (w080701.w702044 p) 2 k (w881762 p 2 (r ^ 2 + 1) F) *
        w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) 1 k :=
    w398150 (w867012 _ w430520) (w135669 w021406) hR
  have w421561 : w859392 p 2 (r ^ 2 + 1) B ∈
      w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub w284538]
      push_cast at w152082 w021406 ⊢
      linarith
    exact w270500.w682818 (φ := w173391 (r ^ 2 + 1)) (fun _ => rfl) (w135669 hle hB)
  have w407711 : P ∈ (Submodule.span (w080701.w702044 p)
      {w199037 p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (w502142 (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        w783971 p (w080701.w702044 p) 2 k (w881762 p 2 (r ^ 2 + 1) F)) *
          w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) w284538 w421561
    rw [← w792763 (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (w398150 le_sup_right le_rfl w991531)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have w676923 : P ∈ w271546 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      w360719 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p) (w369643 (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, w022361⟩
  have w219420 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) w937202
    exact_mod_cast this
  have hrel := w166259 hMin w027095 w878374 w720662 hF.1 hr hy hxy hm ha₀
  have hz := w512847 p 2 k (r ^ 2 + 1) F (w551180 r F x y) _ (by norm_num) hrel w991531
  rw [map_sub, w234977 p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ w445462⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w248363, w261715⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact w398150 le_sup_left le_rfl w407711
  · have hU : w199037 p (fun _ : w502142 (r ^ 2 + 1) => 2) (w080701.w702044 p)
        (MvPolynomial.map (Int.castRingHom _) (w326793 (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          w068731 (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : v129527 (w080701.w702044 p) fun _ : w502142 (r ^ 2 + 1) => 2)) w248363
    rw [one_mul] at h1
    simp only [hU]
    exact w398150 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact w398150 le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (w219420 j) w676923)

end w439130.v447140
