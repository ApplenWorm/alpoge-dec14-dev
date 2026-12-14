module
public import P.M16056
public import P.M01572
public import P.M60803
public import P.M41316
public import P.M11370

@[expose] public section

noncomputable section
namespace w387988.w897473.w765157
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w897473 Finset

theorem w187949 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem w897716 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem w368890 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem w983931 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem w157904 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (w321856 : F) (w685942 vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (w321856 * w685942 b ^ m) ≤ P) (w619250 : ∀ b, w (vec b) ≤ μ) :
    w (w321856 * (∑ b, w685942 b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := w983931 w hw fun b => w685942 b * vec b
  have h1 : w (∑ b, w685942 b * vec b) ≤ w (w685942 b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (w619250 b) (by positivity))
  calc w (w321856 * (∑ b, w685942 b * vec b) ^ m) = w w321856 * w (∑ b, w685942 b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w w321856 * (w (w685942 b) * μ) ^ m := by gcongr
    _ = w (w321856 * w685942 b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem w361826 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {w321856 x : F} (hc : w321856 ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (w321856 * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w w321856)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (w321856 * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [w187949 w hc (pow_ne_zero _ hx), w368890] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem w374118 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q w868292 w124014 w037536 w205796 : F} {lam : ℝ}
    (hs : s = q * (w868292 / w124014 / (w037536 / w205796)) / w037536) (hs0 : s ≠ 0) (w645714 : w868292 ≠ 0) (w170498 : w124014 ≠ 0) (w806280 : w037536 ≠ 0)
    (w435065 : w205796 ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w w868292) - Real.log (w w124014) - 2 * Real.log (w w037536) + Real.log (w w205796) := by
  have w190203 : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 w190203) hq
  rw [hs, w897716 w (by positivity) w806280, w187949 w w190203 (by positivity), w897716 w (by positivity)
    (by positivity), w897716 w w645714 w170498, w897716 w w806280 w435065]
  linarith

theorem w250141 {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (w099337 : w439130.w843312.w448691.w538585) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s w568087 κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = w568087 / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (w546330 : w568087 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w w568087) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set w850611 := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have w547309 : w850611 ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have w108786 := w099337 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have w463900 : Real.log (w w850611) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 w547309) w108786
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, w897716 w (by positivity) (pow_ne_zero _ hd), w187949 w (div_ne_zero w546330 hκ₁) w547309,
    w897716 w w546330 hκ₁, w368890]
  push_cast
  linarith

theorem w770236 {F : Type} [Field F] [NumberField F]
    (hpf : w439130.w642147.Frame.v349236.w748709) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem w949694 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem w008310 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem w511992 {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (w573381 : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) w573381.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem w739262 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem w900104 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem w902725 {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (w110329 ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (w494011 : 0 < w110329) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * w110329 ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log w110329 + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ w494011.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ w494011.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem w514369 {w229605 g₂ E w763331 lo ρ w583387 U Q : ℝ} (w406952 : 0 ≤ w229605) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (w971163 : 0 ≤ lo) (hlo : lo ≤ w763331) (w401770 : 0 ≤ ρ) (hρ : ρ ≤ w763331) (w897700 : 0 ≤ w583387) (w442535 : w583387 ≤ w763331)
    (hU : U = 2 * E + (2 * w229605 + 1) * lo) (hQ : Q = ρ + g₂ * U + w583387) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (w229605 + 1) * (E + w763331) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (w229605 + 1) * (E + w763331) := by
  have w262360 : 0 ≤ w763331 := w971163.trans hlo
  have w416294 : 0 ≤ U := by rw [hU]; positivity
  have w721042 : U ≤ (2 * w229605 + 2) * (E + w763331) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * w229605 + 1)]
  have hgU := mul_le_mul_of_nonneg_left w721042 hg
  have w307765 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg w406952 hE
  have h2 := mul_nonneg w406952 w262360
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg w262360
  have h5 := mul_nonneg (mul_nonneg hg w406952) hE
  have w911673 := mul_nonneg (mul_nonneg hg w406952) w262360
  have w137697 : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (w229605 + 1) * (E + w763331) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, w137697⟩

open w439130.w843312.w448691.w261640 in
theorem w707774 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type}
    [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (i : M)
    (z : v294081 P.L F) (hr0 : v455516 P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (v455516 P j o a₀ a₁ i) / v455516 P j o a₀ a₁ i ∈ z.A) (w066881 : v455516 P j o a₀ a₁ i ∈ z.A)
    (d0 : w495069 P j a₀ i ∈ z.A) (w894543 : (w495069 P j a₀ i)⁻¹ ∈ z.A)
    (w012822 : z.val (v455516 P j o a₀ a₁ i) = z.val (w495069 P j a₁ i) * (z.val (w495069 P j a₁ o))⁻¹ *
      (z.val (w495069 P j a₀ i))⁻¹ * z.val (w495069 P j a₀ o)) :
    z.val (v739766 P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (v455516 P j o a₀ a₁ i) / v455516 P j o a₀ a₁ i) *
        (z.val (w495069 P j a₁ i) / z.val (w495069 P j a₁ o) /
          (z.val (w495069 P j a₀ i) / z.val (w495069 P j a₀ o))) / z.val (w495069 P j a₀ i) := by
  have hsl' : v739766 P j o a₀ a₁ i = P.pd (.inr i) (v455516 P j o a₀ a₁ i) / v455516 P j o a₀ a₁ i *
      v455516 P j o a₀ a₁ i * (w495069 P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', v939105 z (z.A.mul_mem m1 w066881) w894543, v939105 z m1 w066881, v122144 z d0 w894543, w012822]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open w439130.w843312.w448691.w261640 w439130.w843312.w448691.w948255 in
theorem w943456 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type}
    [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) {o i : M} (a₀ a₁ : 𝓑.v185394)
    (z : v294081 P.L F) (hi : i ∉ Set.range j) (w152338 : o ≠ i)
    (d0 : w495069 P j a₀ i ∈ z.A) (w761428 : (w495069 P j a₀ i)⁻¹ ∈ z.A) (d1 : w495069 P j a₁ i ∈ z.A)
    (e0 : w495069 P j a₀ o ∈ z.A) (e1 : w495069 P j a₁ o ∈ z.A) (w791086 : (w495069 P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, w006719 P j a b ∈ z.A)
    (w619250 : ∀ b, v821038 P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (w806280 : w495069 P j a₀ i ≠ 0) (w435065 : w495069 P j a₀ o ≠ 0) (w170498 : w495069 P j a₁ o ≠ 0) :
    z.val (v739766 P j o a₀ a₁ i) = z.val (w495069 P j a₀ o) / z.val (w495069 P j a₁ o) *
      ((∑ b, z.val (w006719 P j a₀ b) * z.val (v821038 P (.inr i) b)) *
          (∑ b, z.val (w006719 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (w006719 P j a₁ b) * z.val (v821038 P (.inr i) b)) *
          (∑ b, z.val (w006719 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (w495069 P j a₀ i) ^ 3 := by
  have w403887 : ∀ a, z.val (w495069 P j a i) =
      ∑ b, z.val (w006719 P j a b) * z.val (v821038 P (.inr i) b) := fun a => by
    unfold w495069
    rw [v082918 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (w619250 b).1)]
    exact Finset.sum_congr rfl fun b _ => v939105 z (hdc a b) (w619250 b).1
  have w096897 : ∀ a, (∑ b, w006719 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (w619250 b).2
  have w847280 : ∀ a, z.val (∑ b, w006719 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (w006719 P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [v082918 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (w619250 b).2)]
    exact Finset.sum_congr rfl fun b _ => v939105 z (hdc a b) (w619250 b).2
  have w347418 := w854328 P j a₀ a₁ hi w152338 w806280 w435065 w170498
  rw [w314573 P j hi, w314573 P j hi] at w347418
  set W : P.L := w495069 P j a₀ i * (∑ b, w006719 P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    w495069 P j a₁ i * (∑ b, w006719 P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with w591657
  have w487940 : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (w096897 a₁)) (z.A.mul_mem d1 (w096897 a₀))
  have w133151 : z.val W = (∑ b, z.val (w006719 P j a₀ b) * z.val (v821038 P (.inr i) b)) *
        (∑ b, z.val (w006719 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (w006719 P j a₁ b) * z.val (v821038 P (.inr i) b)) *
        (∑ b, z.val (w006719 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [w591657, v701206 z (z.A.mul_mem d0 (w096897 a₁)) (z.A.mul_mem d1 (w096897 a₀)),
      v939105 z d0 (w096897 a₁), v939105 z d1 (w096897 a₀), w403887, w403887, w847280, w847280]
  have hsl' : v739766 P j o a₀ a₁ i = w495069 P j a₀ o * (w495069 P j a₁ o)⁻¹ * W *
      (w495069 P j a₀ i)⁻¹ ^ 3 := by
    rw [w347418]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', v939105 z (z.A.mul_mem (z.A.mul_mem e0 w791086) w487940) (z.A.pow_mem w761428 3),
    v939105 z (z.A.mul_mem e0 w791086) w487940, v939105 z e0 w791086, v122144 z e1 w791086, v855644 z w761428,
    v122144 z d0 w761428, w133151]
  simp only [div_eq_mul_inv, inv_pow]

end w387988.w897473.w765157
