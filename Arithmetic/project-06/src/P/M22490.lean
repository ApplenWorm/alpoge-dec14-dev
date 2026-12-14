module
public import P.M14444
public import P.M25666
import P.M47726
import P.M60229
import P.M26652

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private theorem w812416 {f u : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ) (h0 : ∀ τ, f τ ≠ 0) {n : ℕ} {L : ℂ}
    (hu : Tendsto u atImInfty (𝓝 L)) (h : ∀ τ, f τ = u τ * qParam p τ ^ n) (τ : ℍ) : f τ = L := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto f atImInfty (𝓝 (L * 0 ^ n)) :=
    (hu.mul ((qParam_tendsto_atImInfty hp).pow n)).congr fun τ => (h τ).symm
  have hs : ∀ γ : SL(2, ℤ), f ∣[(0 : ℤ)] γ = f := fun γ => by
    funext τ
    rw [ModularForm.SL_slash_apply, hinv, neg_zero, zpow_zero, mul_one]
  let G : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
      holo' := hf
      bdd_at_cusps' := fun {a} ha => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
        intro γ _
        rw [hs γ]
        exact hlim.isBigO_one ℝ }
  obtain ⟨a, ha⟩ := ModularFormClass.levelOne_weight_zero_const G
  have hf : f = fun _ => a := ha
  subst hf
  have hL := tendsto_nhds_unique tendsto_const_nhds hlim
  rcases n with _ | n
  · simpa using hL
  · exact absurd (by simpa using hL) (h0 τ)

variable (p) in
structure w021741 (g : ℍ → ℂ) (L : ℂ) : Prop where
  w634477 : ∀ τ : ℍ, 1 / 3 < τ.im → MDiffAt g τ
  ne_zero : ∀ τ : ℍ, 1 / 3 < τ.im → g τ ≠ 0
  w313990 : L ≠ 0
  tendsto : ∃ k : ℤ, Tendsto (fun τ : ℍ => g τ * qParam p τ ^ k) atImInfty (𝓝 L)

omit [Fact p.Prime] in
theorem w021741.const {a : ℂ} (ha : a ≠ 0) : w021741 p (fun _ => a) a :=
  ⟨fun _ _ => mdifferentiableAt_const, fun _ _ => ha, ha, 0, by simp⟩

omit [Fact p.Prime] in
theorem w021741.mul {f g : ℍ → ℂ} {L L' : ℂ} (hf : w021741 p f L) (hg : w021741 p g L') :
    w021741 p (fun τ => f τ * g τ) (L * L') := by
  obtain ⟨k, hk⟩ := hf.tendsto
  obtain ⟨l, hl⟩ := hg.tendsto
  refine ⟨fun τ h => (hf.w634477 τ h).mul (hg.w634477 τ h), fun τ h => mul_ne_zero (hf.ne_zero τ h)
    (hg.ne_zero τ h), mul_ne_zero hf.w313990 hg.w313990, k + l,
    (hk.mul hl).congr fun τ => ?_⟩
  rw [zpow_add₀ (qParam_ne_zero _)]
  ring

omit [Fact p.Prime] in
theorem w021741.v308409 {f : ℍ → ℂ} {L : ℂ} (hf : w021741 p f L) :
    w021741 p (fun τ => (f τ)⁻¹) L⁻¹ := by
  obtain ⟨k, hk⟩ := hf.tendsto
  refine ⟨fun τ h => ?_, fun τ h => inv_ne_zero (hf.ne_zero τ h), inv_ne_zero hf.w313990, -k,
    (hk.inv₀ hf.w313990).congr fun τ => by rw [mul_inv, _root_.zpow_neg]⟩
  exact mdifferentiableAt_iff.2 ((mdifferentiableAt_iff.1 (hf.w634477 τ h)).inv
    (by simpa using hf.ne_zero τ h))

omit [Fact p.Prime] in
theorem w021741.v227210 {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, w021741 p (f i) (L i)) :
    w021741 p (fun τ => ∏ i ∈ s, f i τ) (∏ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w021741.const one_ne_zero
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fact p.Prime] in
theorem w021741.pow {f : ℍ → ℂ} {L : ℂ} (hf : w021741 p f L) (n : ℕ) :
    w021741 p (fun τ => f τ ^ n) (L ^ n) := by
  simpa using w021741.v227210 (s := Finset.range n) fun _ _ => hf

omit [Fact p.Prime] in
theorem w989758 (k : ℤ) : w021741 p (fun τ => qParam p τ ^ k) 1 := by
  refine ⟨fun τ _ => ?_, fun τ _ => zpow_ne_zero _ (qParam_ne_zero _), one_ne_zero, -k, ?_⟩
  · exact ((differentiable_qParam.zpow (Or.inl fun z => qParam_ne_zero z)).mdifferentiable.comp
      mdifferentiable_coe) τ
  · simp [_root_.zpow_neg, zpow_ne_zero k (qParam_ne_zero _)]

theorem w021741.w544771 {N M g : ℍ → ℂ} {L : ℂ} (hg : w021741 p g L)
    (hN : ∀ (γ : SL(2, ℤ)) τ, N (γ • τ) = N τ) (hM : ∀ (γ : SL(2, ℤ)) τ, M (γ • τ) = M τ)
    (w588167 : MDiff M) (w646646 : M ≠ 0) (h : ∀ τ : ℍ, 1 / 3 < τ.im → N τ = g τ * M τ) {τ : ℍ}
    (hτ : 1 / 3 < τ.im) : g τ = L := by
  have hU : IsOpen {τ : ℍ | 1 / 3 < τ.im} := isOpen_lt continuous_const continuous_im
  have w387345 : ∀ γ : SL(2, ℤ), MDiff fun τ : ℍ => γ • τ := fun γ =>
    mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp)
  have w752278 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 1 / 3 < (γ • τ).im → ∀ᶠ z in 𝓝 τ, 1 / 3 < (γ • z).im :=
    fun γ τ h => (w387345 γ τ).continuousAt.eventually (hU.mem_nhds h)
  have key : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 1 / 3 < τ.im → 1 / 3 < (γ • τ).im → g (γ • τ) = g τ := by
    intro γ τ h₁ h₂
    have hM' : ∀ᶠ z in 𝓝[≠] τ, M z ≠ 0 :=
      not_frequently.1 fun hf => w646646 (eq_zero_of_frequently w588167 hf)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] τ)
      (((hg.w634477 _ h₂).comp τ (w387345 γ τ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.w634477 _ h₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hM', nhdsWithin_le_nhds (hU.mem_nhds h₁), nhdsWithin_le_nhds (w752278 γ τ h₂)]
      with z hz hz₁ hz₂
    refine mul_right_cancel₀ hz ?_
    rw [← h z hz₁, ← hN γ z, h _ hz₂, hM, Function.comp_apply]
  choose γ hγ using ModularGroup.exists_one_half_le_im_smul
  have hγ' : ∀ z, 1 / 3 < (γ z • z).im := fun z => lt_of_lt_of_le (by norm_num) (hγ z)
  have hf : ∀ (δ : SL(2, ℤ)) z, 1 / 3 < (δ • z).im → g (γ z • z) = g (δ • z) := fun δ z hz => by
    have := key (γ z * δ⁻¹) (δ • z) hz (by simpa [mul_smul] using hγ' z)
    simpa [mul_smul] using this
  have hfd : MDiff fun z => g (γ z • z) := fun z =>
    ((hg.w634477 _ (hγ' z)).comp z (w387345 (γ z) z)).congr_of_eventuallyEq
      ((w752278 _ z (hγ' z)).mono fun w hw => hf _ w hw)
  have hfi : ∀ (δ : SL(2, ℤ)) z, g (γ (δ • z) • δ • z) = g (γ z • z) := fun δ z => by
    rw [hf (γ (δ • z) * δ) z (by simpa [mul_smul] using hγ' (δ • z)), mul_smul]
  have w029106 : ∀ z, g (γ z • z) ≠ 0 := fun z => hg.ne_zero _ (hγ' z)
  obtain ⟨k, hk⟩ := hg.tendsto
  have hk' : Tendsto (fun z : ℍ => g (γ z • z) * qParam p z ^ k) atImInfty (𝓝 L) := by
    refine hk.congr' ((atImInfty_mem _).2 ⟨1, fun z hz => ?_⟩)
    simp only [Set.mem_ofPred_eq]
    rw [hf 1 z (by rw [one_smul]; linarith), one_smul]
  rw [← one_smul SL(2, ℤ) τ, ← hf 1 τ (by rwa [one_smul])]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine inv_injective (w812416 (p := p) (n := n) (hfd.inv w029106)
      (fun δ z => by simp only [Pi.inv_apply, hfi]) (fun z => inv_ne_zero (w029106 z))
      (hk'.inv₀ hg.w313990) (fun z => ?_) τ)
    simp [mul_comm, qParam_ne_zero]
  · refine w812416 (p := p) (n := n) hfd hfi w029106 hk' (fun z => ?_) τ
    simp [qParam_ne_zero]

private noncomputable def v339629 (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def w764095 (c : w708722 p) (ψ : w892617 p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (w205162 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - v339629 x z₁ z₂)

private theorem w045729 (τ₁ τ₂ : ℍ) :
    w687274 c ψ τ₁ τ₂ = ∑' x, w764095 c ψ x τ₁ τ₂ := rfl

private theorem w547691 (H : w778826 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : w892617 p, ψ.det = t → ∀ (m : ℤ) (X : w892617 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.w138489
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem w352501 {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have w437290 : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs w437290]

private theorem w526951 (A : ℝ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ z : ℂ, Y < z.im → exp A * ‖qParam p z‖ ≤ 1 / 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨max 0 (p * (A + 1) / (2 * π)), le_max_left _ _, fun z hz => ?_⟩
  have h1 : p * (A + 1) / (2 * π) < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : A + 1 ≤ 2 * π * z.im / p := by
    rw [le_div_iff₀ hp]; linarith
  have h3 : -2 * π * z.im / p = -(2 * π * z.im / p) := by ring
  calc exp A * ‖qParam p z‖ = exp (A + -2 * π * z.im / p) := by
        rw [norm_qParam, Real.exp_add]
    _ ≤ exp (-1) := Real.exp_le_exp.mpr (by rw [h3]; linarith)
    _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le

private theorem w416412 {K : ℝ} (hK : 0 ≤ K) {w : ℂ} (hw : 0 < w.im) :
    ∃ r : ℝ, 0 < r ∧ exp (K * r) * ‖qParam p w‖ < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨π * w.im / (p * (K + 1)), by positivity, ?_⟩
  have e : K * (π * w.im / (p * (K + 1))) = K / (K + 1) * (π * w.im / p) := by
    field_simp
  have w854993 : K / (K + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hpos : 0 < π * w.im / p := by positivity
  have h4 : K * (π * w.im / (p * (K + 1))) ≤ π * w.im / p := by
    rw [e]; exact mul_le_of_le_one_left hpos.le w854993
  have h3 : -2 * π * w.im / p = -2 * (π * w.im / p) := by ring
  rw [norm_qParam, ← Real.exp_add]
  exact lt_of_lt_of_eq (Real.exp_lt_exp.mpr (by rw [h3]; linarith)) Real.exp_zero

private theorem w536467 {ρ₁ ρ₂ : ℝ} (w519175 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (w706071 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (C : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one w519175 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one w706071 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem w889901 {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : w892617 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (w784983 : ρ₁ ≤ 1) (w885717 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖v339629 x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖w764095 c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have w283647 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have w998666 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have w379370 : ‖v339629 (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [v339629, ZMod.stdAddChar_apply]
  have w740289 : ‖v339629 (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [w379370]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one w283647 w784983 (by omega))
          (pow_le_of_le_one w998666 w885717 (by omega)) (by positivity) w283647
      _ ≤ 1 / 2 := hρ
  refine ⟨w740289, ?_⟩
  have w463900 : ‖Complex.log (1 - v339629 (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -v339629 (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, w379370] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := w352501 (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have w639332 : ‖(w205162 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖w764095 c ψ (i, b, j) z₁ z₂‖ =
        ‖(w205162 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - v339629 (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul w639332 w463900 (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem w896114 {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem w732232 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖v339629 x z w‖ < 1) : DifferentiableAt ℂ (fun z => w764095 c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => v339629 x z w) z := by
    unfold v339629; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (w896114 h))

theorem w021865 {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (ofComplex ((a * (τ : ℂ) + b) / d) : ℂ) = (a * (τ : ℂ) + b) / d ∧
      (ofComplex ((a * (τ : ℂ) + b) / d)).im = a * τ.im / d := by
  have w588651 : ((a * (τ : ℂ) + b) / d).im = a * τ.im / d := by
    rw [← Complex.ofReal_natCast d, Complex.div_ofReal_im]
    simp
  have hpos : 0 < ((a * (τ : ℂ) + b) / d).im := by
    rw [w588651]
    have := τ.im_pos
    positivity
  rw [ofComplex_apply_of_im_pos hpos]
  exact ⟨rfl, w588651⟩

theorem w799447 {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) :
    MDiff fun τ : ℍ => ofComplex ((a * (τ : ℂ) + b) / d) := fun τ => by
  have h : MDiff fun τ : ℍ => (a * (τ : ℂ) + b) / d :=
    (show Differentiable ℂ fun z : ℂ => (a * z + b) / d by fun_prop).mdifferentiable.comp
      mdifferentiable_coe
  refine (mdifferentiableAt_ofComplex ?_).comp τ (h τ)
  rw [← (w021865 b ha hd τ).1]
  exact im_pos _

omit [Fact p.Prime] in
private theorem w345470 {a d : ℕ} (b : ℕ) (ha : 0 < a) (hd : 0 < d) {ω : ℂ} {k : ℕ}
    (hω : ω ≠ 0) (h : ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k) :
    w021741 p (fun τ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ω := by
  have hs : Tendsto (fun τ : ℍ => ofComplex ((a * (τ : ℂ) + b) / d)) atImInfty atImInfty := by
    refine tendsto_comap_iff.2 ?_
    have h1 : Tendsto (fun τ : ℍ => a * τ.im / d) atImInfty atTop :=
      (tendsto_comap.const_mul_atTop (by exact_mod_cast ha)).atTop_div_const (by exact_mod_cast hd)
    exact h1.congr fun τ => (w021865 b ha hd τ).2.symm
  refine ⟨fun τ _ => (CuspForm.discriminant.holo'.comp (w799447 b ha hd)) τ,
    fun τ _ => ModularForm.discriminant_ne_zero _, hω, -k, ?_⟩
  have h2 := (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hs).const_mul ω
  rw [mul_one] at h2
  refine h2.congr fun τ => ?_
  have := qParam_ne_zero (h := p) τ
  rw [ModularForm.discriminant_eq_q_prod, (w021865 b ha hd τ).1, h, Function.comp_apply,
    (w021865 b ha hd τ).1, _root_.zpow_neg, zpow_natCast]
  field_simp

private theorem w646569 (z : ℂ) : qParam p z ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem w174056 (k : Fin 2) (ψ : w892617 p) {N : ℕ} (hN : p ∣ N) :
    w021741 p (fun τ => (w510283 k ψ τ / ModularForm.discriminant τ) ^ N) 1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hΔ : w021741 p (fun τ => ModularForm.discriminant τ) 1 := by
    simpa using w345470 (p := p) (k := p) 0 one_pos one_pos one_ne_zero fun τ => by
      simp [w646569]
  obtain ⟨a, b, d, ha, hd, ω, hω, he, hD⟩ : ∃ a b d : ℕ, 0 < a ∧ 0 < d ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      (w510283 k ψ = fun τ : ℍ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ∧
      ∃ k : ℕ, ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k := by
    by_cases h : ψ 1 0 = 0
    · refine ⟨p, 0, 1, hp0, one_pos, 1, one_pow _, by funext τ; simp [w510283, h], p * p,
        fun τ => ?_⟩
      rw [pow_mul, w646569]
      simp only [qParam, ← Complex.exp_nat_mul, one_mul]
      congr 1
      push_cast
      ring
    · set b := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hb
      refine ⟨1, b, p, one_pos, hp0, Complex.exp (2 * π * Complex.I * b / p), ?_,
        by funext τ; simp [w510283, h, hb], 1, fun τ => ?_⟩
      · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I b]
        congr 1
        field_simp
      · simp only [qParam, pow_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨l, hl⟩ := hD
  obtain ⟨N, rfl⟩ := hN
  have w038838 : ω ≠ 0 := by
    rintro rfl
    simp [hp0.ne'] at hω
  rw [he]
  simpa [pow_mul, hω, div_eq_mul_inv] using
    ((w345470 b ha hd w038838 hl).mul hΔ.v308409).pow (p * N)

theorem w582644 (H : w778826 t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : w892617 p, ψ.det = t →
      w021741 p (fun τ => Complex.exp (w687274 c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := w416412 (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, w597482, hY⟩ := w526951 (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖v339629 x z σ‖ ≤ 1 / 2 ∧ ‖w764095 c ψ x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine w889901 hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := w536467 (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have w800715 : DifferentiableOn ℂ (fun z => ∑' x, w764095 c ψ x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (w732232 x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, w764095 c ψ x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - v339629 x τ σ) atImInfty (𝓝 1) := by
      simpa [v339629] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [w764095] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (w800715.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [w045729] using hlim.cexp

theorem w891439 (w513829 : w871048) : ∃ Y : ℝ, ∀ ρ : ℍ, Y < ρ.im → ∃ u : ℍ → ℂ,
    w021741 p u (0 - qParam 1 ρ) ∧ ∀ τ : ℍ, 1 / 3 < τ.im →
      qParam p τ ^ p - qParam 1 ρ = u τ * (w949631 τ - w949631 ρ) := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.w054570
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable fun n => (a n : ℂ) * z ^ n := fun z hz => by
    rcases eq_or_ne z 0 with rfl | w333658
    · exact w093386 _
    · simpa [qParam_right_inv one_ne_zero w333658] using
        (ha ⟨_, im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.1 hz) w333658⟩).summable
  set J : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n with w094489
  have w112085 : AnalyticOnNhd ℂ J (Metric.ball 0 1) := by
    simpa only [Metric.eball_ofReal] using
      (w619955 one_pos hsum).analyticOnNhd
  have w632629 : J 0 = 1 := (tsum_eq_single 0 fun n hn => by simp [hn]).trans (by simp [ha0])
  have w941490 : ∀ τ : ℍ, J (qParam 1 τ) = qParam 1 τ * w949631 τ := fun τ => (ha τ).tsum_eq
  have hq : ∀ τ : ℍ, qParam 1 τ ∈ Metric.ball (0 : ℂ) 1 := fun τ => by
    simpa using (norm_qParam_lt_iff zero_lt_one 0 τ.1).mpr τ.2
  have h0 := w112085 0 (Metric.mem_ball_self one_pos)
  have hc : ContinuousAt (fun z => z * deriv J z - J z) 0 :=
    (continuousAt_id.mul h0.deriv.continuousAt).sub h0.continuousAt
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 ((qParam_tendsto_atImInfty one_pos).eventually
    (hc.eventually_ne (y := 0) (by simp [w632629])))
  refine ⟨max Y 3, fun ρ hρ => ?_⟩
  set w := qParam 1 ρ with hw
  have hw0 : w ≠ 0 := qParam_ne_zero _
  set φ : ℂ → ℂ := fun z => w * J z - z * J w with hφ
  have w366310 : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (w112085.differentiableOn.const_mul _).sub (differentiableOn_id.mul_const _)
  have w573381 : DifferentiableOn ℂ (dslope φ w) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (hq ρ))).2 w366310
  have w008990 : ∀ τ : ℍ, (qParam 1 τ - w) * dslope φ w (qParam 1 τ) =
      qParam 1 τ * w * (w949631 τ - w949631 ρ) := fun τ => by
    rw [← smul_eq_mul, sub_smul_dslope]
    simp only [hφ, hw, w941490]
    ring
  have w961853 : ∀ τ : ℍ, 1 / 3 < τ.im → dslope φ w (qParam 1 τ) ≠ 0 := fun τ hτ => by
    by_cases w351924 : qParam 1 τ = w
    · have hd := (((w112085 w (hq ρ)).differentiableAt.hasDerivAt.const_mul w).sub
        ((hasDerivAt_id w).mul_const (J w))).deriv
      rw [w351924, dslope_same, show deriv φ w = _ from hd, one_mul]
      exact hY ρ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hρ))
    · intro hz
      have hj := w008990 τ
      rw [hz, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero] at hj
      obtain ⟨g, rfl⟩ := (w513829.2 ρ τ).1 (hj.resolve_left (mul_ne_zero (qParam_ne_zero _) hw0)).symm
      by_cases hg : g 1 0 = 0
      · obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hg
        apply w351924
        rw [hn ρ, ModularGroup.coe_T_zpow_smul_eq, hw]
        simp [qParam, mul_add, Complex.exp_add, mul_comm (2 * π * Complex.I : ℂ) (n : ℂ)]
      · have h1 := ModularGroup.im_smul_eq_div_normSq g ρ
        have h2 : ((g 1 0 : ℝ) * ρ.im) ^ 2 ≤ _ := c_mul_im_sq_le_normSq_denom g ρ
        have h3 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
          exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hg)
        have h4 : 3 < ρ.im := lt_of_le_of_lt (le_max_right _ _) hρ
        rw [h1, lt_div_iff₀ (normSq_denom_pos _ ρ.im_ne_zero)] at hτ
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ρ.im)]
  have hvt : w021741 p (fun τ => dslope φ w (qParam 1 τ)) (-1) := by
    refine ⟨fun τ _ => ((w573381.differentiableAt (Metric.isOpen_ball.mem_nhds (hq τ))).comp (τ : ℂ)
      (differentiable_qParam _)).mdifferentiableAt.comp τ (mdifferentiable_coe τ), w961853,
      by norm_num, 0, ?_⟩
    have h1 := (w573381.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      (qParam_tendsto_atImInfty one_pos)
    have h2 : dslope φ w 0 = -1 := by
      rw [dslope_of_ne _ hw0.symm, slope_def_field]
      simp [hφ, w632629, hw0]
    simpa [h2, Function.comp_def] using h1
  refine ⟨_, by simpa using ((w989758 (p := p) p).mul (w021741.const hw0)).mul hvt.v308409,
    fun τ hτ => ?_⟩
  have := w961853 τ hτ
  rw [w646569]
  field_simp
  linear_combination w008990 τ

end w387988
