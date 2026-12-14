module
public import P.M01820

@[expose] public section

noncomputable section
namespace w387988.w875162.w003660
open MvPowerSeries IsLocalRing Finsupp w156377

theorem w020799 (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem w038834 (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (w020799 Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem w810493 {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem w886935 (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := w038834 Λ D
  obtain ⟨b', hb'⟩ := w038834 Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨w810493 (hb q hq), w810493 (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def w277912 (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem w365154 (hθ : v907411 Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    w277912 θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [w277912, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem w616792 (hθ : v907411 Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (w277912 θ a) := by
  have : w277912 θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [w277912, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem w139617 (hθ : v907411 Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    w884518 Λ η N (w277912 θ a) := by
  refine ⟨w616792 hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have w344415 : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [w277912, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, w344415, one_mul, hsum]

theorem w536438 : w884518 Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem v067581 {N : ℕ} {u v : ℂ → ℂ} (hu : w884518 Λ η N u) (w573381 : w884518 Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ v124024 Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, w573381, rfl⟩
  · exact Submodule.subset_span ⟨v, u, w573381, hu, funext fun z => mul_comm _ _⟩

theorem w393159 {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ w112260 :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem w983642 {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    w693501 j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [w693501, h.fderiv]
  simp [Pi.single_apply]

theorem w388288 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (w324956 x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change w324956 x f 0 = f x
  simp [w324956]

theorem w304114 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (w324956 x f) = w693501 j f x := by
  change w324956 x f (single j 1) = _
  fin_cases j <;> simp [w324956]

theorem w871760 (w560522 : w914200) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ w112260) (hg : g ∈ w112260) :
    w324956 x (f * g) = w324956 x f * w324956 x g := by
  obtain ⟨ι, -, h⟩ := (w560522 x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem w035912 (w560522 : w914200) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ w112260) (hg : g ∈ w112260) :
    w324956 x (f + g) = w324956 x f + w324956 x g := by
  obtain ⟨ι, -, h⟩ := (w560522 x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem w496401 (w560522 : w914200) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ w112260) :
    w324956 x (c • f) = c • w324956 x f := by
  obtain ⟨ι, -, h⟩ := (w560522 x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem w854533 (w560522 : w914200) (x : Fin 2 → ℂ) : w324956 x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (w560522 x).1
  simpa [h] using map_zero ι

theorem w858224 (w560522 : w914200) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ w112260) (n : ℕ) :
    w324956 x (f ^ n) = w324956 x f ^ n := by
  obtain ⟨ι, -, h⟩ := (w560522 x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem w845617 (ol : w944816) {F : w599573 ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (w599573 ℂ) ^ 2 := by
  classical
  rw [w375355 ol]
  refine nat_le_order fun μ hμ => ?_
  rw [w377979] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem w620014 {F U : w599573 ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (w599573 ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (w599573 ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (w599573 ℂ) := v047981.2 (by simp)
  have hX : d • (X i : w599573 ℂ) ∈ maximalIdeal (w599573 ℂ) :=
    Submodule.smul_of_tower_mem _ _ (v047981.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem w943558 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (w277912 θ a) (a 0) ≠ 0 := by
  have e : w277912 θ a = (fun t => θ (t - a 0)) * w277912 θ (Fin.tail a) := by
    ext t; simp [w277912, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (w616792 hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((w365154 hθ _ _).2 h)


def w538800 {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → w599573 ℂ) (w560522 : w914200)
    (he : ∀ n, ∀ h ∈ v124024 Λ η n, h ∈ w112260) (n : ℕ) : Submodule ℂ (Γ → w599573 ℂ) where
  carrier := {v | ∃ h ∈ v124024 Λ η n, v = fun γ => w324956 (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [w035912 w560522 _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [w854533 w560522]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [w496401 w560522 _ c (he n _ m), smul_mul_assoc]⟩

end w003660

open w003660 w156377 MvPowerSeries IsLocalRing Finsupp in
theorem w377179 : w003660 := by
  intro ol w560522 sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ v124024 Λ η n, h ∈ w112260 := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ v124024 Λ η a, ∀ g ∈ v124024 Λ η b, f * g ∈ v124024 Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := w038834 Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => w810493
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := w277912 θ ![b₀, -b₀]
  set χ := w277912 θ ![b₀, -b₀, b₀, -b₀]
  have hφ : w884518 Λ η 1 φ := w139617 hθ rfl _ (by simp)
  have hχ : w884518 Λ η 2 χ := w139617 hθ rfl _ (by simp [Fin.sum_univ_four])
  have w018247 : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (w365154 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have w549795 : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (w365154 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ v124024 Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (w018247 γ 0) (w018247 γ 1)
  have w620232 : ∀ n, w ^ n ∈ v124024 Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, w536438, w536438, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → w599573 ℂ := fun γ => (w324956 (x γ) w)⁻¹
  have hW : ∀ γ, w324956 (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [w388288]; exact hw0 γ)
  have w547309 : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, w620232 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := w538800 Λ η x W w560522 he
  have one : ∀ n, (1 : Γ → w599573 ℂ) ∈ V n := fun n => ⟨w ^ n, w620232 n, funext fun γ => by
    rw [Pi.one_apply, w858224 w560522 _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → w599573 ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [w871760 w560522 _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, w884518 Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', w917417⟩ := w886935 Λ c (insert c D)
    refine ⟨w277912 θ ![c, b, b', -(c + b + b')], w139617 hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (w365154 hθ _ _).2 fun j => ?_⟩
    · by_contra w713276
      exact (w365154 hθ _ _).1 w713276 0 (by simp)
    · have hc := w917417 c (Finset.mem_insert_self c D)
      simpa using w943558 hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := w917417 d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' w713276
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact w713276 (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, w363611, -, w572745⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, v067581 hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [w388288, w363611]
    · simp only [map_mul, map_pow, w388288]
      exact mul_ne_zero (mul_ne_zero (w572745 _ (Finset.mem_singleton_self _) hi) (w549795 γ i.rev)) (pow_ne_zero 2 (w547309 γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (w599573 ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (w599573 ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, w363611, hψ', -⟩ := hψ (x γ i) ∅
    set F := w324956 (x γ) fun z => ψ (z i)
    set G := w324956 (x γ) fun z => χ (z i.rev)
    have w560890 : w324956 (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      w871760 w560522 _ (w393159 hψs.1 i) (w393159 hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [w388288]; exact w363611
    have w783819 : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (w599573 ℂ) ^ 2 :=
      w845617 ol hF0 fun j => by rw [w304114, w983642 hψs.1]
    refine ⟨2, _, ⟨_, v067581 hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, w388288]
      exact mul_ne_zero (w549795 γ i.rev) (pow_ne_zero 2 (w547309 γ))
    · rw [w560890, mul_assoc]
      exact Ideal.mul_mem_right _ _ (v047981.2 hF0)
    · rw [w560890, mul_assoc]
      exact w620014 w783819
  obtain ⟨L, hL⟩ := w247468 V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, w573381⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (w375355 ol).1 ?_⟩
  have hp : (w324956 (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show w324956 (x γ) h - y γ = (w324956 (x γ) h * W γ ^ L - y γ * W γ ^ L) * w324956 (x γ) w ^ L by
    linear_combination (-(w324956 (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (w573381 γ)

end w387988.w875162
