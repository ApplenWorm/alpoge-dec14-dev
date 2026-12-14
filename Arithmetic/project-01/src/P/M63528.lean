import P.M72764
import P.M28137
import P.M67784

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial

section arith

theorem w036820 (k : ℕ) : 2 ≤ w468242 k := by
  unfold w468242
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem w192814 (k : ℕ) : 36 * k ^ 3 ≤ w468242 k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have w306891 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold w468242
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem w156193 (k : ℕ) : (0 : ℝ) < w468242 k := by
  have := w036820 k
  exact_mod_cast (show 0 < w468242 k by omega)

theorem w057114 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / w468242 k ≤ w164545 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ w468242 k := by exact_mod_cast w192814 k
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
  have hx : (x.1 l : ℕ) < w468242 k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ w468242 k := max_le h2 hx.le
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
    v957260 p ω (Finsupp.mapDomain (w482171 (κ := κ) (φ := φ) (s := s) n) b) = v957260 p (fun l => ω (.inl l)) b := by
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
    have hc : 0 ≤ w164545 k / k + 3 / w468242 k := by unfold w164545; positivity
    have h3 : (w164545 k / k + 3 / w468242 k) * v957260 p 1 b ≤ (w164545 k / k + 3 / w468242 k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have w799314 : w164545 k / k * k = w164545 k := by field_simp
    have w040426 : 3 / (w468242 k : ℝ) * k = 3 * k / w468242 k := by ring
    have h4 : (w164545 k / k + 3 / w468242 k) * k = w164545 k + 3 * k / w468242 k := by rw [add_mul, w799314, w040426]
    have h5 := w463882 i
    have key : v957260 p (fun l => τ l + (w164545 k / k + 3 / w468242 k)) b ≤ w528054 x i := by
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

end w439130.w949381
