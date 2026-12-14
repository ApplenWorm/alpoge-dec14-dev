import P.M61888
import P.M28137
import P.M67784

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial

variable [v074912]

namespace w304296

theorem w977345 : v023688 0 = 0 := by simp [v023688]

theorem w536627 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    v023688 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have w239411 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have w463900 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : v023688 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem w283887 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : w885911 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ v074912.sz k ∧ 2 / (v074912.sz k : ℝ) ≤ w164545 k / k ∧ w164545 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((w889255 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        w164545 k / k * v074912.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have w809222 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : w164545 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold w164545; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have w777271 : 24 * (k:ℝ) ^ 3 ≤ v074912.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ v074912.sz k by have := v074912.w641148 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem v799560 {a τ t e R J : ℝ} (w513829 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) w513829
  linarith

theorem v150566 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem w040007 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem v873229 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem v310244 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have w157310 : 0 < R := by linarith
  have w632629 : 0 ≤ J := by nlinarith
  have w409268 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ w409268 w157310]; nlinarith
  have w860464 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 w632629
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left w632629 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have w911673 : Q * R ≤ J := by nlinarith
  nlinarith

end w304296

end w439130.w949381.w391179

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial

variable [v074912]

section arith

theorem w036820 (k : ℕ) : 2 ≤ v074912.sz k := by have := v074912.w641148 k; omega

theorem w192814 (k : ℕ) : 36 * k ^ 3 ≤ v074912.sz k := by have := v074912.w641148 k; omega

private theorem w156193 (k : ℕ) : (0 : ℝ) < v074912.sz k := by
  have := w036820 k
  exact_mod_cast (show 0 < v074912.sz k by omega)

theorem w057114 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / v074912.sz k ≤ w164545 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ v074912.sz k := by exact_mod_cast w192814 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have w157310 := w156193 k
  have w053627 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [w164545, div_le_div_iff₀ w157310 w053627]
  nlinarith

theorem w667576 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < w864701 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < w443216 k := by unfold w443216; positivity
  have he : 0 < w164545 k := by unfold w164545; positivity
  have hc : 0 < w591178 k s 1 := by
    unfold w591178
    rw [if_neg one_ne_zero]
    positivity
  unfold w864701
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w644318 (x : v167553 ι φ s k) (l : ι) : (w754010 x l : ℝ) ≤ 1 := by
  have h2 := w036820 k
  have hx : (x.1 l : ℕ) < v074912.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ v074912.sz k := max_le h2 hx.le
  simp only [w754010, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (w156193 k)]
  exact_mod_cast hle

private theorem w383554 (x : v167553 ι φ s k) (l : w534253 ι κ φ s) : (w029735 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact w644318 x l
  · simp [w029735]
  · simp [w029735]
  · exact w644318 x l
  · simp [w029735]

theorem w512153 (x : v167553 ι φ s k) (i : Fin s) (l : ι) : (w980071 κ x i (.inl l) : ℝ) = w754010 x l := by
  have hT : (Sum.inl l : w534253 ι κ φ s) ∈ w591434 κ i := by simp [w591434]
  simp only [w980071, hT, ↓reduceIte]
  rfl

theorem w187900 (x : v167553 ι φ s k) (i : Fin s) (l : w534253 ι κ φ s) :
    (w980071 κ x i l : ℝ) ≤ w502878 (w591434 κ i) l := by
  by_cases h : l ∈ w591434 κ i
  · simp only [w980071, w502878, h, ↓reduceIte]
    exact w383554 x l
  · simp [w980071, w502878, h]

theorem w980959 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : v174850 dep) :
    v957260 p (fun l => τ l + c) b = v957260 p τ b + c * v957260 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb =>
    rw [w763942, w763942, w763942, ha, hb]; ring
  | single v e =>
    simp only [v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem w916716 : Function.Injective (w482171 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : v973332 (w198376 ι κ φ n s) => u.1) h
  simp only [w482171, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem w256491 (ω : w534253 ι κ φ s → ℝ) (b : v174850 (fun _ : ι => n)) :
    v957260 p ω (Finsupp.mapDomain (w482171 (κ := κ) (φ := φ) (s := s) n) b) =
            v957260 p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [Finsupp.mapDomain_add, w763942, w763942, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [v957260, Finsupp.weight_single]
    rfl

theorem w085677 {ω : w534253 ι κ φ s → ℝ} {γ : ℝ} {P : v129527 (w080701.w702044 p) (fun _ : ι => n)}
    (h : P ∈ w271546 p _ (w080701.w702044 p) (fun l => ω (.inl l)) γ) :
    v602423 (κ := κ) (φ := φ) (s := s) p n P ∈ w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) ω γ := by
  classical
  refine w606670.2 fun a ha => ?_
  change a ∈ (rename (w482171 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective w916716] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [w256491]
  exact w606670.1 h b hb

theorem w923681 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → v129527 K dep), (∀ a, Q a ∈ w271546 p dep K ω γ) → ∏ a, Q a ∈ w271546 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := w294710 (h 0) (w923681 m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem w972435 : w933089 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N w604799 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, w463882⟩ := w604799
  have w416637 : 0 ≤ w528054 x i := by unfold w528054; positivity
  have w166399 := w057114 hk
  have he : 0 ≤ w164545 k := by unfold w164545; positivity
  have hfac : ∀ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) (fun l => (w980071 κ x i l : ℝ)) (w528054 x i) := by
    intro a
    apply w085677
    refine w606670.2 fun b hb => ?_
    have h1 : v957260 p 1 b ≤ k := w606670.1 (hP a).1 b hb
    have h2 : v957260 p τ b ≤ γ i := w606670.1 (hP a).2 b hb
    have hc : 0 ≤ w164545 k / k + 3 / v074912.sz k := by unfold w164545; positivity
    have h3 : (w164545 k / k + 3 / v074912.sz k) * v957260 p 1 b ≤ (w164545 k / k + 3 / v074912.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have w799314 : w164545 k / k * k = w164545 k := by field_simp
    have w040426 : 3 / (v074912.sz k : ℝ) * k = 3 * k / v074912.sz k := by ring
    have h4 : (w164545 k / k + 3 / v074912.sz k) * k = w164545 k + 3 * k / v074912.sz k := by rw [add_mul, w799314, w040426]
    have h5 := w463882 i
    have key : v957260 p (fun l => τ l + (w164545 k / k + 3 / v074912.sz k)) b ≤ w528054 x i := by
      rw [w980959]
      linarith
    refine (w946431 (fun l => ?_) b).trans key
    show (w980071 κ x i (.inl l) : ℝ) ≤ _
    rw [w512153]
    linarith [(hfτ l).2]
  have w728137 := w923681 m (fun a => v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := w360855.w333856 (w187900 (κ := κ) x i) le_rfl hR
  have hmul := w294710 w728137 hR'
  have hθ := w667576 s hk
  have w128625 : 0 < N := lt_of_lt_of_le (w156193 k) hN
  have w575453 := mul_le_mul_of_nonneg_right hm w416637
  have w467238 := mul_pos hθ w128625
  refine w516864.2 fun a ha => ?_
  have hd := w606670.1 hmul a ha
  unfold w148637
  nlinarith

end w439130.w949381.w391179

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179

variable [v074912]

theorem w072374 (k : ℕ) : 100 * k ^ 3 ≤ v074912.sz k := by have := v074912.w641148 k; omega

theorem w423376 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < w591178 k s j ∧ 0 ≤ w591178 k s (j - 1) ∧ w591178 k s (j - 1) ≤ w591178 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ w864701 k s ∧ w864701 k s ≤ w591178 k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * w443216 k) := by
    unfold w443216; apply one_div_pos.mpr; nlinarith
  have hr : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold w164545; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : w591178 k s j = 1 / (4 * w443216 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold w591178; rw [if_neg (by omega), hr]
  have hc1 : w591178 k s 1 = 1 / (4 * w443216 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold w591178; rw [if_neg (by omega), hr]
  have hcpos : 0 < w591178 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have w290353 : 0 < w591178 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have w405475 : 0 ≤ w591178 k s (j - 1) ∧ w591178 k s (j - 1) ≤ w591178 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : w591178 k s (j - 1) = 1 / (4 * w443216 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold w591178; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : w591178 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold w591178; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have w125360 : w864701 k s = w591178 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold w864701; rw [← hr]; ring
  have w792323 : w591178 k s 1 ≤ w591178 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, w405475.1, w405475.2, ?_, ?_⟩
  · rw [w125360]; exact div_nonneg (mul_nonneg w290353.le hr0.le) (by norm_num)
  · rw [w125360]
    have := mul_le_mul_of_nonneg_right w792323 hr0.le
    linarith

theorem w555309 (K R w c e c1 w456816 mu ga w362906 S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (w450995 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (w690632 : 0 ≤ w456816) (w125360 : w456816 ≤ w / 20) (w952903 : mu ≤ (1 + 2 * K) * w456816) (w722207 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (w854799 : w362906 ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * w456816) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * w456816 ≤ S) :
    c * w362906 + mu + w456816 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have w053404 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have w221876 : 0 < R := by linarith
  have w961853 : 0 ≤ 1 / R := one_div_nonneg.mpr w221876.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR w961853
    have w666257 : R * (1 / R) = 1 := mul_one_div_cancel w221876.ne'
    linarith
  have w834004 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have w172921 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have w459039 := mul_le_mul_of_nonneg_left hF w834004
  have w367924 := mul_le_mul_of_nonneg_left hF w172921
  have w926895 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have w047994 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right w450995 hu1
  have w260135 : w456816 * (1 / K) ≤ w456816 := mul_le_of_le_one_right w690632 hu1
  have w645496 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg w450995 (mul_nonneg (by positivity) w961853)
  have w239012 : 0 ≤ w456816 * (K ^ 2 * (1 / R)) := mul_nonneg w690632 (mul_nonneg (by positivity) w961853)
  have w210908 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga w722207 hw
  have w881752 : w456816 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul w125360 hga w722207 (by linarith)
  have w413376 : K * w456816 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left w125360 hK0.le
  have w921354 : w456816 ≤ K * w456816 := le_mul_of_one_le_left w690632 hK
  have w247991 : 12 * K ^ 4 * w * w362906 ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left w854799 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have w064955 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right w064955 hw
  have w654583 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans w064955) hw
  have w882884 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw w053404
  linarith

theorem w292457 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have w220495 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have w736210 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb w736210
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have w000095 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => w220495 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem w751227 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (w221876 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have w205450 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr w221876.le)
  have w143579 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have w220495 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact w205450
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum w220495
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => w205450)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard w205450
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have w660186 : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have w800715 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have w354342 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left w660186 ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left w143579 (by linarith)
  linarith

theorem w301847 : w928867 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ w371900 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have w053404 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (v074912.sz k : ℝ) := by exact_mod_cast w072374 k
  have w221876 : (0 : ℝ) < v074912.sz k := by linarith
  have w078812 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : w164545 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ w164545 k := by rw [heC]; positivity
  have w176982 : w164545 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have w789554 : w164545 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) w176982
  have w532511 : 0 ≤ w164545 k / k := div_nonneg he0 hK0.le
  have w980654 : ∀ j, j < s → ∑ f, (g j f : ℝ) * w371900 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * w371900 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right w078812 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have w148649 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := w980654 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have w710418 : ∀ l, ⌈(τ l + w164545 k / k) * (v074912.sz k : ℝ)⌉₊ < v074912.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + w164545 k / k) * (v074912.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) w221876.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + w164545 k / k) * (v074912.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (v074912.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) w221876.le
    have h3 : (⌈(τ l + w164545 k / k) * (v074912.sz k : ℝ)⌉₊ : ℝ) < v074912.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * w164545 k) * (v074912.sz k : ℝ)⌉₊ ≤ k * k * v074912.sz k := by
    intro i
    have w183926 := w148649 i i.isLt
    have w528902 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * w164545 k) * (v074912.sz k : ℝ) := mul_nonneg (by linarith) w221876.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * w164545 k) * (v074912.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (v074912.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) w221876.le
    have h4 : (v074912.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (v074912.sz k : ℝ) := le_mul_of_one_le_left w221876.le hK2
    have h3 : (⌈(γ i + 2 * w164545 k) * (v074912.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * v074912.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + w164545 k / k) * (v074912.sz k : ℝ)⌉₊, w710418 l⟩,
      fun i => ⟨⌈(γ i + 2 * w164545 k) * (v074912.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (v074912.sz k : ℝ) ≤ w371900 i f)), ?_, ?_, ?_⟩

  · unfold w313708
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + w164545 k / k) * (v074912.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) w221876.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + w164545 k / k) * (v074912.sz k : ℝ))
      have h3 : (τ l + w164545 k / k + 3 / (v074912.sz k : ℝ)) * (v074912.sz k : ℝ) =
          (τ l + w164545 k / k) * (v074912.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) w221876.ne']
      unfold w754010
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ w221876]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ w221876, h3]
        apply max_le <;> linarith
    · intro i
      unfold w528054
      dsimp only
      rw [le_div_iff₀ w221876]
      exact Nat.le_ceil _
  · unfold w551207
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold w148637 w136913 w153652 w528054
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, w911698, w036250, w965683, w440749⟩ := w423376 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ w591178 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : w591178 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ w591178 k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have w952903 : w762717 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * w864701 k s := by
        unfold w762717
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) w965683
      have w854799 : (⌈(γ ↑i + 2 * w164545 k) * (v074912.sz k : ℝ)⌉₊ : ℝ) / (v074912.sz k : ℝ) ≤
          γ ↑i + 2 * w164545 k + 1 / (v074912.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * w164545 k + 1 / (v074912.sz k : ℝ)) * (v074912.sz k : ℝ) =
            (γ ↑i + 2 * w164545 k) * (v074912.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel w221876.ne'
        rw [div_le_iff₀ w221876, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) w221876.le)).le
      refine w555309 (k : ℝ) (v074912.sz k : ℝ) (w591178 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (w591178 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-w591178 k s (↑i + 1)) * h12) heC w911698 w036250 w965683 w440749 w952903 hi.2.1
        (w148649 i i.isLt) w854799 ?_
      refine w751227 _ (k : ℝ) (v074912.sz k : ℝ) _ (w864701 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => w371900 ↑i f) hK0.le w221876 (by linarith) w965683 w078812 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold w136913 w153652
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, w911698, -, w965683, -⟩ := w423376 k s (↑i + 1) hk (by omega) (by omega)
      have hb : w591178 k s (↑i + 1) - 2 * w591178 k s (↑i + 1 - 1) - 4 * w864701 k s ≤ w591178 k s (↑i + 1) := by
        linarith
      exact w292457 _ (k : ℝ) (w591178 k s (↑i + 1)) _ (w864701 k s) (fun f => g ↑i f)
        (fun f => w371900 ↑i f) hK0.le hcpos.le hb w965683 w078812
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end w439130.w949381.w391179

end

end
