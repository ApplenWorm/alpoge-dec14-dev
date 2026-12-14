import P.M65210
import P.M28137
import P.M67784

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w357961 w357961.w560388.w846893 MvPolynomial

variable [v074912]

section arith

private theorem w366709 (k : ℕ) : 2 ≤ v074912.sz k := by have := v074912.w641148 k; omega

private theorem w404322 (k : ℕ) : 36 * k ^ 3 ≤ v074912.sz k := by have := v074912.w641148 k; omega

private theorem w325991 (k : ℕ) : (0 : ℝ) < v074912.sz k := by
  have := w366709 k
  exact_mod_cast (show 0 < v074912.sz k by omega)

private theorem w057114 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / v074912.sz k ≤ v823908.w929299
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ v074912.sz k := by exact_mod_cast w404322 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have w157310 := w325991 k
  have w053627 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [v823908.w929299, div_le_div_iff₀ w157310 w053627]
  nlinarith

private theorem w667576 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < v823908.w004386 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < v823908.w871036 k := by unfold v823908.w871036; positivity
  have he : 0 < v823908.w929299 k := by unfold v823908.w929299; positivity
  have hc : 0 < v823908.w749975 k s 1 := by
    unfold v823908.w749975
    rw [if_neg one_ne_zero]
    positivity
  unfold v823908.w004386
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w620229 (x : w095908 ι φ s k) (l : ι) : (w523261 x l : ℝ) ≤ 1 :=
    by
  have h2 := w366709 k
  have hx : (x.1 l : ℕ) < v074912.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ v074912.sz k := max_le h2 hx.le
  simp only [w523261, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (w325991 k)]
  exact_mod_cast hle

private theorem w109413 (x : w095908 ι φ s k) (l : v823908.w988133 ι κ φ s) :
    (w629505 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact w620229 x l
  · simp [w629505]
  · simp [w629505]
  · exact w620229 x l
  · simp [w629505]

private theorem w512153 (x : w095908 ι φ s k) (i : Fin s) (l : ι) : (w479210 κ x i
    (.inl l) : ℝ) = w523261 x l := by
  have hT : (Sum.inl l : v823908.w988133 ι κ φ s) ∈ v823908.w692926 κ i :=
      by simp [v823908.w692926]
  simp only [w479210, hT, ↓reduceIte]
  rfl

private theorem w187900 (x : w095908 ι φ s k) (i : Fin s) (l : v823908.w988133 ι κ φ s) :
    (w479210 κ x i l : ℝ) ≤ w502878 (v823908.w692926 κ i) l := by
  by_cases h : l ∈ v823908.w692926 κ i
  · simp only [w479210, w502878, h, ↓reduceIte]
    exact w109413 x l
  · simp [w479210, w502878, h]

private theorem w980959 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : v174850 dep) :
    v957260 p (fun l => τ l + c) b = v957260 p τ b + c * v957260 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb =>
    rw [w763942, w763942, w763942, ha, hb]; ring
  | single v e =>
    simp only [v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem w916716 : Function.Injective (v823908.w809312 (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : v973332 (v823908.w651953 ι κ φ n s) => u.1) h
  simp only [v823908.w809312, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem w256491 (ω : v823908.w988133 ι κ φ s → ℝ) (b : v174850 (fun _ : ι => n)) :
    v957260 p ω (Finsupp.mapDomain (v823908.w809312 (κ := κ) (φ := φ) (s := s) n) b) = v957260 p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [Finsupp.mapDomain_add, w763942, w763942, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [v957260, Finsupp.weight_single]
    rfl

private theorem w085677 {ω : v823908.w988133 ι κ φ s → ℝ} {γ : ℝ} {P : v129527 (w080701.w702044 p)
    (fun _ : ι => n)}
    (h : P ∈ w271546 p _ (w080701.w702044 p) (fun l => ω (.inl l)) γ) :
    v823908.w928214 (κ := κ) (φ := φ) (s := s) p n P ∈ w271546 p (v823908.w651953 ι κ φ n s)
        (w080701.w702044 p) ω γ := by
  classical
  refine w606670.2 fun a ha => ?_
  change a ∈ (rename (v823908.w809312 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective w916716] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [w256491]
  exact w606670.1 h b hb

private theorem w923681 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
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

theorem w368728 : w066917 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N w604799 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, w463882⟩ := w604799
  have w416637 : 0 ≤ w862382 x i := by unfold w862382; positivity
  have w166399 := w057114 hk
  have he : 0 ≤ v823908.w929299 k := by unfold v823908.w929299; positivity
  have hfac : ∀ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      w271546 p (v823908.w651953 ι κ φ n s) (w080701.w702044 p) (fun l => (w479210 κ x i l : ℝ))
              (w862382 x i) := by
    intro a
    apply w085677
    refine w606670.2 fun b hb => ?_
    have h1 : v957260 p 1 b ≤ k := w606670.1 (hP a).1 b hb
    have h2 : v957260 p τ b ≤ γ i := w606670.1 (hP a).2 b hb
    have hc : 0 ≤ v823908.w929299 k / k + 3 / v074912.sz k :=
        by unfold v823908.w929299; positivity
    have h3 : (v823908.w929299 k / k + 3 / v074912.sz k) * v957260 p 1 b ≤ (v823908.w929299 k / k +
        3 / v074912.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have w799314 : v823908.w929299 k / k * k = v823908.w929299 k := by field_simp
    have w040426 : 3 / (v074912.sz k : ℝ) * k = 3 * k / v074912.sz k := by ring
    have h4 : (v823908.w929299 k / k + 3 / v074912.sz k) * k = v823908.w929299 k + 3 * k /
        v074912.sz k := by rw [add_mul, w799314, w040426]
    have h5 := w463882 i
    have key : v957260 p
        (fun l => τ l + (v823908.w929299 k / k + 3 / v074912.sz k)) b ≤ w862382 x i := by
      rw [w980959]
      linarith
    refine (w946431 (fun l => ?_) b).trans key
    show (w479210 κ x i (.inl l) : ℝ) ≤ _
    rw [w512153]
    linarith [(hfτ l).2]
  have w728137 := w923681 m
      (fun a => v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := w360855.w333856 (w187900 (κ := κ) x i) le_rfl hR
  have hmul := w294710 w728137 hR'
  have hθ := w667576 s hk
  have w128625 : 0 < N := lt_of_lt_of_le (w325991 k) hN
  have w575453 := mul_le_mul_of_nonneg_right hm w416637
  have w467238 := mul_pos hθ w128625
  refine w516864.2 fun a ha => ?_
  have hd := w606670.1 hmul a ha
  unfold v823908.w051713
  nlinarith

end w403962.w895625
