module

public import P.M75744

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w080701
open w903466 v767560 w191077
variable {p : ℕ} [Fact p.Prime]

structure v873289 (W : w630197 p) where
  w173384 : (ℝ → ℝ≥0) → (w131897 → ZMod p) → W.M.F
  eqv : ∀ γ, w485894 p γ → Eqv (w173384 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → w052702 p W.M
  w470404 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, w485894 p γ → d ≠ 0 → (B ι).F γ d = w173384 γ (v489398 p ι d)
  one : ∀ e, w369767 e → w173384 1 e = w851296 W e
  w909116 : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = w851296 W (w807336 ι i φ) ⊞₂ w457746 W (w490805 p ι i)

private theorem w066052 {Γ : Type} [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') :
    ∃ g : w328301, w205776 g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem w506093 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : w630197 p}
theorem w480219 [W.IsDense] : Nonempty (v873289 W) := ⟨{
  w173384 γ := w963006 (v489398 p (.refl ℕ) (e p 0)) ((w748276 W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (w621449 (w651216 (w506093 0)) (w708093 hγ (w506093 0))).1
  m := (w748276 W (.refl ℕ)).m
  B := w748276 W
  w470404 ι := w387304 W ι _
  link ι _ _ hγ hd := w232464 hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := w066052 (w651216 (ι := .refl ℕ) (w506093 0)) hE
    rw [w470654 (w708093 w735187 (w506093 0)), w883282 (w506093 0), w700113 g (w118172 _)]
  w909116 _ _ _ h h₀ := w616928 h₀ (w895865.2 h) }⟩

namespace v873289
variable [W.IsDense] (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {e e' : w131897 → ZMod p}

section w874488
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem w611921 (ι : ℕ ↪ ℕ) (g : w328301) (hγ : w485894 p γ) {d : v954643 p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.w173384 γ (w205776 g (v489398 p ι d)) := by
  rw [w052702.w838187, D.link ι γ d hγ hd, D.eqv γ hγ g _ (w651216 hd)]
omit [W.IsDense] in
private theorem v074849 (he : w369767 e) : ∃ B : w052702 p W.M, B.m = D.m ∧ ∀ {γ}, w485894 p γ →
    D.w173384 γ e = B.F γ (w357961.w080701.e p 0) := by
  obtain ⟨g, rfl⟩ := w066052 (w651216 (ι := .refl ℕ) (w506093 0)) he
  exact ⟨(D.B _).move g, D.w470404 _, fun hγ => (D.w611921 _ g hγ (w506093 0)).symm⟩
omit [W.IsDense] in
private theorem w000454 {φ : w042895 p} (h₀ : φ ≠ 0) {n : ℕ} (hn : v804745 (Finset.range n) φ) :
    (D.B ι).H 1 φ = w878558 W ι (Finset.range n) φ := D.w909116 ι φ n (w895865.1 hn) h₀

private theorem w353686 {I : Finset v642603} (hI : ∀ l, v558972 p (ι l) ∉ I) {y : W.M.F} (hy : w964890 I y) :
    (D.B ι).w543273 y := by
  refine (D.B ι).w095315 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d w735187 hd, D.one _ (w651216 hd), w044525, w450247 (w629075 fun l _ => hI l)
      (w386961 (w118172 d)) (w523317 subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (w081960 hφ).exists
    rw [D.w000454 hφ.1 hn, w044525,
      w450247 (w629075 fun l _ => hI l) (w444905 _ φ) (w913850 _ φ) hy]
private theorem w165834 (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : w610132 y) : (D.B ι).w543273 y :=
  D.w353686 (I := ∅) (by simp) fun g _ _ _ => hy g

private def v821038 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] v954643 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end w874488

private theorem w499718 : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.w470404 (.refl ℕ)]
  exact (D.B _).w122488

include hγ
theorem w228972 : w762319 (D.w173384 γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := w066052 (w651216 (ι := .refl ℕ) (w506093 0)) hE
  rw [← D.w611921 _ g hγ (w506093 0), w052702.w838187]
  refine w521195.g (fun y hy => ?_) g
  rw [w044525, ((D.w165834 _ hy).w740982 hγ).1 _ (w506093 0)]⟩
theorem v791575 (he : w369767 e) {c : ZMod p} (hc : c ≠ 0) : D.w173384 γ (fun ω => c * e ω) = D.w173384 γ e := by
  obtain ⟨g, rfl⟩ := w066052 (w651216 (ι := .refl ℕ) (w506093 0)) he
  rw [← D.w611921 _ g hγ (w506093 0), ← w052702.w777231 _ hγ hc, D.w611921 _ g hγ (smul_ne_zero hc (w506093 0)), w246463]
  rfl
theorem smul (he : w369767 e) (c : ℝ≥0) : D.w173384 (c • γ) e = c • D.w173384 γ e := by
  obtain ⟨B, -, hB⟩ := D.v074849 he
  rw [hB hγ, hB (hγ.smul c), B.w306921 hγ c (w506093 0)]
section Two
include hγ'
theorem add (he : w369767 e) : D.w173384 (γ + γ') e = D.w173384 γ e ⊞₂ D.w173384 γ' e := by
  obtain ⟨B, -, hB⟩ := D.v074849 he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.w793539 hγ hγ' (w506093 0)]
theorem w360990 (he : w369767 e) : w530770 (D.w173384 γ e) (D.w173384 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.v074849 he
  rw [hB hγ, hB hγ', B.w418773 hγ hγ' (w506093 0), hm]
theorem congr (he : w369767 e) (h : γ =ᵐ[D.m] γ') : D.w173384 γ e = D.w173384 γ' e := by
  obtain ⟨B, hm, hB⟩ := D.v074849 he
  rw [hB hγ, hB hγ', B.w477003 hγ hγ' (hm ▸ h) (w506093 0)]
omit hγ' in
private theorem w660243 : Le (D.w173384 γ) (D.w173384 γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := w066052 (w291054 (ι := .refl ℕ) w103506) hE
  obtain ⟨rfl, rfl⟩ : w205776 g (v489398 p (.refl ℕ) (w357961.w080701.e p 0)) = E ∧ w205776 g (v489398 p (.refl ℕ) (w357961.w080701.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : w357961.w080701.e p 0 + w357961.w080701.e p 1 ≠ 0 := fun h => by simpa [w357961.w080701.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).w357752 hγ w103506
  rwa [D.w611921 _ g hγ (w506093 0), D.w611921 _ g hγ (w506093 1), D.w611921 _ g hγ ne, w964112] at this
private theorem v243013 (he : w369767 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.w173384 γ e ⊞₂ D.w173384 (γ' - γ) e = D.w173384 γ' e := by
  rw [← D.add hγ (hγ'.v121055 hγ.1) he]
  exact D.congr (hγ.add (hγ'.v121055 hγ.1)) hγ' he (D.w499718.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.w173384 γ) (D.w173384 γ') := by
  refine v171196.2 (w405072.2 fun E' w745764 => ?_)
  rw [← D.v243013 hγ hγ' w745764 h]
  exact w074979.box (D.w228972 hγ) ((D.eqv γ hγ).v062926 w745764) ((D.eqv _ (hγ'.v121055 hγ.1)).v062926 w745764)
    (w405072.1 (v171196.1 (D.w660243 hγ)) E' w745764)
end Two
theorem v296260 (he : w369767 e) : w530770 (w851296 W e) (D.w173384 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.w360990 w735187 hγ he
omit hγ in
private theorem w016370 (he : w369767 e) (ϱ : ℝ≥0) : D.w173384 (fun _ => ϱ) e = ϱ • w851296 W e := by
  rw [← D.one e he, ← D.smul w735187 he]
  exact congrArg (D.w173384 · e) (funext fun _ => (mul_one ϱ).symm)
theorem w963061 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.w173384 γ) fun e => ϱ • w851296 W e := fun E E' hE => by
  beta_reduce
  rw [← D.w016370 (w250976.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem v665726 (he : w369767 e) : D.w173384 0 e = 0 := (D.w016370 he 0).trans (w903466.v720974 _)
theorem w550038 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := w651216 (ι := .refl ℕ) (w506093 (p := p) 0)
  have mass := D.v296260 w735187 he
  rw [D.one _ he, w206583, w761826 he.1, he.H, ZMod.card] at mass
  exact ⟨D.w470404 (.refl ℕ) ▸ inferInstance, D.w499718, by simpa using mass.symm⟩

private theorem w024786 {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • w381257 s u = w381257 s fun α => c • u α := by
  unfold w381257
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons a l ih => exact (w658576 c (u a) _).trans (congrArg _ ih)
private theorem w728385 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : w381257 s u = 0 := by
  rw [← w903466.v720974 (w381257 s u), w024786, w381257, w381257]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), w903466.v171606])
private theorem w191323 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    w381257 Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), w665105 (w717349 (u α) 0) (Finset.notMem_erase α _),
    w728385 fun β hβ => h β (Finset.ne_of_mem_erase hβ), w360789]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem w864353 (he : w369767 e) : w848504 {x | ∃ γ, w485894 p γ ∧ x = D.w173384 γ e} where
  zero := ⟨0, .const 0, (D.v665726 he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem w394187 (he : w369767 e) {γ₀ γ γ'} (w730233 : w485894 p γ₀) (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    w530770 (D.w173384 γ₀ e) (D.w173384 (γ + γ') e) = w530770 (D.w173384 γ₀ e) (D.w173384 γ e) + w530770 (D.w173384 γ₀ e) (D.w173384 γ' e) := by
  obtain ⟨B, -, hB⟩ := D.v074849 he
  obtain ⟨𝒦, flat, mem, -⟩ := B.w084757 (fun _ : Unit => w357961.w080701.e p 0) (fun _ => w864331 p 0)
    (fun _ => (w895506 0).w605775 fun h => by simpa [w864331] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [w357961.w080701.e, w864331]
  rw [D.add hγ hγ' he, hB w730233, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () w730233).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ γ α, w485894 p γ → D.w173384 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, w485894 p (γ α)) ∧ x = w381257 Finset.univ fun α => D.w173384 (γ α) (E α) := by
  obtain ⟨w405995, indep⟩ := w834876.1 hE
  obtain ⟨Z, -, w512847⟩ := w264918 Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, w485894 p (γ α)) (hγ' : ∀ α, w485894 p (γ' α)) =>
    w890687 indep w512847.symm (fun α => D.w864353 (w405995 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.w228972 hγ).w252960 _ (w405995 α), (D.eqv γ hγ).v062926 (w405995 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (w140289 Z).1.zero (w140289 Z).1.zero
  simp only [w360789, w468558, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, w485894 p (γ α)) → (∀ α, w485894 p (γ' α)) →
      (w381257 Finset.univ fun α => D.w173384 (γ α) (E α)) ⊞₂ (w381257 Finset.univ fun α => D.w173384 (γ' α) (E α)) =
        w381257 Finset.univ fun α => D.w173384 (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (w405995 _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (w728385 fun α _ => D.v665726 (w405995 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [w024786, D.smul (hγ _) (w405995 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, w730233, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ w730233 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ w730233 hγ).2.2.1,
      (prod γ₀ γ' w730233 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.w394187 (w405995 α) (w730233 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [w191323 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.v665726 (w405995 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (w140289 _).1.w381257 fun α _ =>
      ((D.eqv _ (hγ α)).v062926 (w405995 α)).mono fun _ _ h => congrFun h α⟩

private theorem w634693 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ} (hγ : w485894 p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have w433116 := (w485894.const (p := p) ϱ).v121055 hγ.1
  have sum := hγ.add w433116
  have all := (w735187 (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.w122488).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [v758105, ← w206583, ← w206583, B.w317515 all all hφ, B.w317515 sum sum hφ, B.w317515 all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.w084757 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have w224517 : B.F _ d ⊞₂ B.H _ φ = 0 := B.w224517 w433116 hφ (hd ▸ one_ne_zero)
  rw [← B.w524043 w735187 ϱ hφ, congr, B.w063142 hγ w433116 hφ,
    flat.v084743 (mem _ () hγ).2 (mem _ () w433116).2 (mem _ () w433116).1, w661912 (B.H _ φ) (B.F _ d), w224517,
    w360789]

omit [W.IsDense] in
private theorem w326537 {n : ℕ} {φ : w042895 p} (hn : v804745 (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, w509259 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => v639987 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem w418630 {n : ℕ} {E : Fin n → w131897 → ZMod p} (φ : w042895 p)
    {Z : w131897 → hyp (Finset.range n) φ → ZMod p} (w512847 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : w851296 W Z =
      w851296 W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, w509259 p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine w715882 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [w512847, w512847]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, v821038 Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [v821038, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have w105405 : w509259 p n (v821038 Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [v821038, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [w512847, val] using congrFun h ⟨_, w105405, by simpa only [apply _ w105405, val] using a.2⟩

theorem w361818 {n : ℕ} {B : w036615} {E : Fin n → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : w052702 p W.M, B'.m = D.m ∧
      (∀ γ (d : v954643 p), w485894 p γ → d ≠ 0 → w509259 p n d → B'.F γ d = D.w173384 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : w042895 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        w851296 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.v480196 W) ∧
      ∀ γ (φ : w042895 p), w485894 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        w521195 (B'.H γ φ) ∧ B.w662836 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := w375809 (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : v954643 p), w485894 p γ → d ≠ 0 → w509259 p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.w173384 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.w611921 _ g hγ hd, hg d hn]
  have hH : ∀ φ : w042895 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      w851296 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.v480196 W := fun φ hn h₀ => by
    rw [w052702.w289700, D.w000454 h₀ (w895865.2 hn), w687141, neg]
    exact congrArg (· ⊞₂ _) (w418630 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.w470404 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [w052702.w289700]
    refine w521195.g (fun y hy => ?_) g
    rw [w044525, ((D.w165834 _ hy).w740982 hγ).2.1 φ ((w895865.2 hn).w605775 h₀)]
  · obtain ⟨ϱ, w041845⟩ := hγ.2
    obtain ⟨d, w105405, hd⟩ := w326537 (w895865.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have w433116 := (w485894.const (p := p) ϱ).v121055 hγ.1
    have on : ∀ {Γ : Type} {Z : w131897 → Γ}, w704569 Z (fun ω α => E α ω) → B.w901580 Z := fun h =>
      hB.ge.trans (w032979 h)
    have sum : ∀ {ω ω' : w131897} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [w634693 _ hγ (fun μ hμ => w041845 ⟨μ, hμ, rfl⟩) ((w895865.2 hn).w605775 h₀) hd, hH φ hn h₀, hF _ d w433116 d₀ w105405]
    refine (w607628 B).1.box _ ((w607628 B).1.smul ϱ _ ((w607628 B).1.box _ ?_ _ B.w208856.2)) _ ?_
    · exact (w866599 (hE.1.w966344 fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ w433116).v062926 (hg d w105405 ▸ (w651216 d₀).w205776 g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem w732381 (ι : ℕ ↪ ℕ) (d d' : v954643 p) (v : OnePoint (ZMod p)) :
    v489398 p ι (w990774 p d d' v) = w339665 (v489398 p ι d) (v489398 p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [w990774, w339665, w964112, w246463, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem w222595 (v : OnePoint (ZMod p)) : w990774 p (w357961.w080701.e p 0) (w357961.w080701.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact w506093 1
  | coe s => exact fun h => by simpa [w990774, w357961.w080701.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem w083852 {Γ Δ : Type} [Fintype Γ] {E E' : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (w745764 : w369767 E')
    (h : Indep E Z) (h' : Indep E' Z) : w294322 (v908891 E Z) (v908891 E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, w745764.2]

theorem w075728 {Δ : Type} {Z : w131897 → Δ} (he : w369767 (v908891 e e')) (w512847 : Indep (v908891 e e') Z) {γ} (hγ : w485894 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, v050344 Z (y v)) (s) :
    v812354 p N (fun v => D.w173384 γ (w339665 e e' v) ⊞₂ y v) s =
      v812354 p N (fun v => D.w173384 γ (w339665 e e' v)) s ⊞₂ v812354 p N y s := by
  obtain ⟨I, hI⟩ := w512847.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (w885452 (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have w278090 : ∀ l, v558972 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have w405995 := w291054 (ι := ι) (w103506 (p := p))
  have dep : DependsOn (v908891 (v489398 p ι (w357961.w080701.e p 0)) (v489398 p ι (w357961.w080701.e p 1))) (v114596 p ι {0, 1} : Set v642603) :=
    fun _ _ h => Prod.ext (w486403 (Finsupp.support_single_subset.trans (by simp)) h)
      (w486403 (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (w405995.1.v908891 ⟨I, hI⟩) (he.1.v908891 ⟨I, hI⟩)
    (w083852 w405995 he (w188743 dep hI (w629075 fun l _ => w278090 l)) w512847)
  obtain ⟨rfl, rfl, fix⟩ : w205776 g (v489398 p ι (w357961.w080701.e p 0)) = e ∧ w205776 g (v489398 p ι (w357961.w080701.e p 1)) = e' ∧ w205776 g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (w990774 p (w357961.w080701.e p 0) (w357961.w080701.e p 1) v) =
      D.w173384 γ (w339665 (w205776 g (v489398 p ι (w357961.w080701.e p 0))) (w205776 g (v489398 p ι (w357961.w080701.e p 1))) v) := fun v => by
    rw [← w052702.w838187, D.w611921 ι g hγ (w222595 v), w732381]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).w075728 w103506 hγ N y (fun v w573381 => D.w353686 w278090 ((hy v w573381).w658189 hI)) s).1
  simp only [w497732, w862898, line] at this
  rwa [w996528 N (fun v w573381 => hy v w573381 g fix), w996528 N fun v w573381 => congrArg (_ ⊞₂ ·) (hy v w573381 g fix)] at this
end v873289

end w357961.w080701
