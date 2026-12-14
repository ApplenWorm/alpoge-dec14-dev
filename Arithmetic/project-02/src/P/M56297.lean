import P.M98970
import P.M46365

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height
open w439130.w733592.w726078 w439130.w733592.w254250

namespace w439130.w633140

theorem w015276 : w190835 := by
  classical
  intro w412164 w361512 smooth w663608 w144373 w375838 L K _ _ _ _ _ X Δ n E Y w217862 hgt
  have w065407 : v316879 X := w217862.2.1
  obtain ⟨w569949, p, -, w655835, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((w412164 L K X Δ n w217862).2 E p w569949 w655835).1 hgt
  have w423081 : Δ.w778047 m (fun a => (τ a : K)) fun i => (f i : K) := (w361512 L K X Δ n p m _ _ w217862).1 htf
  obtain ⟨r, t, w997872, G₀, hti, hT₀, hbound⟩ :=
    w475743 w663608 L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) w655835 w423081
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, w748697, hbo⟩ := w144373 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X w065407
  let w753229 : Finset K := w997872 ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun w560522 : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn w560522.1 w560522.2))
  obtain ⟨A₁, hA₁⟩ := w663608 L K (Set.range X.x) w753229
  refine ⟨G, g, A₀ ∪ A₁, hG, w748697, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps w180066 => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w191959 := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have w799057 : ∀ a ∈ w753229, a ∈ w700020 X F := fun a ha =>
    w554026 ((w191959 a ha).1 (by rw [X.w501751]; trivial))
  obtain ⟨B, φ, w362383⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : v294081 K F := ⟨B, φ⟩ with hs
  have w928715 : w793652 X s.A s.φ y := w362383
  obtain ⟨T, w555678, w236722⟩ := w375838 F S
  have w734129 : w653730 Δ T y := w236722 L K X Δ y hcp
  set z := comp (w630346 F) s with hz
  have w338755 : ∀ a ∈ s.A, a ∈ z.A := fun a ha => w585182.2 ⟨ha, Subring.mem_top _⟩
  have w525928 : ∀ a, z.val a = s.val a := fun a => by rw [hz, w939580, w839334]
  have w926297 : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.v684650.v407544 z w := fun w hw =>
    w949724 L K X Δ F F s (w630346 F) y T w w928715 w734129 (w358943 F)
      (fun j l => w799057 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [w839334]; exact hw c hc⟩)
  have w554030 : w733592.w788542 z w997872 := fun a ha => by
    rcases w928715.1 a (w799057 a (by simp [w753229, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (w338755 a h)
    · exact Or.inr ⟨w338755 _ h, by rw [w525928, w557432 s h]; exact h0⟩
  obtain ⟨w307765, w835036, w108896⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 w362383 hmaps w180066
  have w630345 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => w338755 _ (w835036 a ha (w799057 _ (by simp [w753229, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact w338755 _ (w928715.w154774 (q : F)).1
  have w784663 : Q 0 ≠ 0 := fun h => w307765 (by simp [h])
  have w573381 : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := w108896 i (w799057 _ (by simp [w753229]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, w557432 s h]; exact hQi)
    rw [e1, w525928, e2, mul_div_cancel_left₀ _ w784663]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := w441119 F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (v142292 w).le
  have w875409 : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact w555678
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w220495 : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd w554030 w630345 hq w926297 (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [w573381] at h1
    have w966046 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have w948457 : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) w966046
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left w948457 (abs_nonneg _)
      _ = _ := by ring
  have w715335 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [w715335]
        exact logHeight_smul_eq_logHeight _ w784663
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := w733592.w753478.w243799 _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => w220495 i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end w439130.w633140
