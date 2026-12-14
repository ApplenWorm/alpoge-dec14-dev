import P.M96740

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace w439130.w705092.w823593.w752922

variable {k d : ℕ}

theorem w634737 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

abbrev w478571 (k d : ℕ) : Type := {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}

def w361988 (k d : ℕ) : Set (w209440 k d × ℂ) := {w | (w.1.F w.2).Separable}

theorem w561200 {a b x : ℝ} (hx : x ∈ Icc a b) :
    a + (projIcc 0 1 zero_le_one ((x - a) / (b - a)) : ℝ) * (b - a) = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · subst hab; simp; linarith [hx.1, hx.2]
  · have hba : 0 < b - a := sub_pos.2 hab
    rw [projIcc_of_mem _ ⟨div_nonneg (sub_nonneg.2 hx.1) hba.le,
      (div_le_one hba).2 (by linarith [hx.2])⟩]
    field_simp
    ring

theorem w079232 (hP : w734492) (hk : 0 < k) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {c : A → w209440 k d × ℂ} {g₁ g₂ : A → ℂ} (hc : Continuous c)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hreg : ∀ x, ((c x).1.F (c x).2).Separable)
    (hr₁ : ∀ x, ((c x).1.F (c x).2).IsRoot (g₁ x)) (hr₂ : ∀ x, ((c x).1.F (c x).2).IsRoot (g₂ x))
    {x₀ : A} (h₀ : g₁ x₀ = g₂ x₀) : g₁ = g₂ := by
  have w511153 := ((hP k d hk).1).isCoveringMap_restrictPreimage
  let G₁ : A → (fun z : w478571 k d => z.1.1) ⁻¹' w361988 k d :=
    fun x => ⟨⟨(c x, g₁ x), hr₁ x⟩, hreg x⟩
  let G₂ : A → (fun z : w478571 k d => z.1.1) ⁻¹' w361988 k d :=
    fun x => ⟨⟨(c x, g₂ x), hr₂ x⟩, hreg x⟩
  have hG : G₁ = G₂ := w511153.eq_of_comp_eq (((hc.prodMk hg₁).subtype_mk _).subtype_mk _)
    (((hc.prodMk hg₂).subtype_mk _).subtype_mk _) (by funext x; rfl) x₀ (by apply Subtype.ext; apply Subtype.ext; simp [G₁, G₂, h₀])
  funext x
  simpa [G₁, G₂] using congrArg (fun z => z.1.1.2) (congrFun hG x)

theorem w275855 (hP : w734492) (hk : 0 < k) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ → w209440 k d × ℂ} {g₁ g₂ : ℝ → ℂ} (hc : ContinuousOn c (Icc a b))
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hreg : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).Separable)
    (hr₁ : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).IsRoot (g₁ x))
    (hr₂ : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).IsRoot (g₂ x)) (h₀ : g₁ a = g₂ a) : g₁ b = g₂ b := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h := w079232 hP hk (A := Icc a b) (c := fun x => c x) (g₁ := fun x => g₁ x)
    (g₂ := fun x => g₂ x) hc.domRestrict hg₁.domRestrict hg₂.domRestrict (fun x => hreg x x.2)
    (fun x => hr₁ x x.2) (fun x => hr₂ x x.2) (x₀ := ⟨a, left_mem_Icc.2 hab⟩) h₀
  exact congrFun h ⟨b, right_mem_Icc.2 hab⟩

theorem w038472 (hP : w734492) (hk : 0 < k) {A : Type*}
    [TopologicalSpace A] (H : unitInterval × A → w209440 k d × ℂ) (f : A → ℂ) (hH : Continuous H)
    (hf : Continuous f) (hreg : ∀ z, ((H z).1.F (H z).2).Separable)
    (h₀ : ∀ x, ((H (0, x)).1.F (H (0, x)).2).IsRoot (f x)) :
    ∃ G : unitInterval × A → ℂ, Continuous G ∧ (∀ z, ((H z).1.F (H z).2).IsRoot (G z)) ∧
      ∀ x, G (0, x) = f x := by
  have w511153 := ((hP k d hk).1).isCoveringMap_restrictPreimage
  let H' : C(unitInterval × A, w361988 k d) := ⟨fun z => ⟨H z, hreg z⟩, hH.subtype_mk _⟩
  let f' : C(A, (fun z : w478571 k d => z.1.1) ⁻¹' w361988 k d) :=
    ⟨fun x => ⟨⟨(H (0, x), f x), h₀ x⟩, hreg _⟩,
      (((hH.comp (continuous_const.prodMk continuous_id)).prodMk hf).subtype_mk _).subtype_mk _⟩
  have w408703 : ∀ x, H' (0, x) =
      (w361988 k d).restrictPreimage (fun z : w478571 k d => z.1.1) (f' x) := fun x => rfl
  let L := w511153.liftHomotopy H' f' w408703
  refine ⟨fun z => (L z).1.1.2, ?_, fun z => ?_, fun x => ?_⟩
  · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp L.continuous))
  · have e : (L z).1.1.1 = H z :=
      congrArg Subtype.val (congrFun (w511153.liftHomotopy_lifts H' f' w408703) z)
    have hr := (L z).1.2
    rw [e] at hr
    exact hr
  · show (L (0, x)).1.1.2 = f x
    rw [show L (0, x) = f' x from w511153.liftHomotopy_zero H' f' w408703 x]
    rfl

def w907964 (k : ℕ) (m : ℤ) (L : ℂ) : ℂ := exp ((L + 2 * π * I * m) / k)

theorem w060153 (hk : 0 < k) (m : ℤ) (L : ℂ) : w907964 k m L ^ k = exp L := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [w907964, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_add]
  have : 2 * π * I * m = m * (2 * π * I) := by ring
  rw [this, exp_int_mul_two_pi_mul_I, mul_one]

theorem w559610 (m : ℤ) (L : ℂ) :
    w907964 k m (L - 2 * π * I) = w907964 k (m - 1) L := by
  simp only [w907964]
  congr 2
  push_cast
  ring

theorem w955549 (hk : 0 < k) {m m' : ℤ} {L : ℂ}
    (h : w907964 k m L = w907964 k m' L) : m ≡ m' [ZMOD k] := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  have h1 : (2 * π * I) * ((m : ℂ) - m') = (2 * π * I) * (n * k) := by
    have := congrArg (· * (k : ℂ)) hn
    simp only [add_mul, div_mul_cancel₀ _ hk'] at this
    linear_combination this
  have h2 : ((m - m' : ℤ) : ℂ) = ((n * k : ℤ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ hpi h1
  have h3 : m - m' = n * k := by exact_mod_cast h2
  exact Int.modEq_iff_dvd.mpr ⟨-n, by linear_combination -h3⟩

theorem w371816 (m : ℤ) : Continuous (w907964 k m) := by
  unfold w907964
  fun_prop

theorem w234475 {T : ℂ} (h : T.im < 0) : log (-T) - π * I = log T := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem w131063 {T : ℂ} (h : 0 < T.im) : log (-T) - π * I = log T - 2 * π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]
  ring

theorem w971184 (hk : 0 < k) {r : ℝ} {t T : ℂ} (ht : t ^ k = T)
    (hT : (|r| + 1) ^ k ≤ ‖T‖) : r < ‖t‖ := by
  have h1 : (|r| + 1) ^ k ≤ ‖t‖ ^ k := by rw [← norm_pow, ht]; exact hT
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hk.ne').mp h1
  linarith [le_abs_self r]

end w439130.w705092.w823593.w752922
