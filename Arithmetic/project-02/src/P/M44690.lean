import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical

namespace w551207

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w876856 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : w553964 y ≤ w553964 x := by
  unfold w553964
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem w313055 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : w553964 (x ⊔ y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (w876856 hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (w876856 hy hxy)]

theorem w987527 (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem w925592 (w544947 : w476863 L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    v114827 fun b : w267866 L t => w553964 (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | w713276
  · have := (w544947.product 1 one_ne_zero).1
    simpa [w553964] using this
  induction w713276 using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (w544947.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : w267866 L t => w553964 ((Finset.cons a s ha).sup b.1)) =
        fun b => min (w553964 (b.1 a)) (w553964 (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact w313055 (w987527 b.1 ha0)
        (lt_of_lt_of_le (w987527 b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact w544947.map₂ min _ _ (by simp) (w544947.product a ha0).1 ih'

theorem w106109 {ι : Type} [Fintype ι] (s : ι → F) (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) :
    v807956 s P b = ((Finset.univ.image fun i => P.val (s i / P.v901826 ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold v807956
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.v901826 ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.v901826 ^ low s P))) (Finset.mem_univ i)

theorem w528939 (w544947 : w476863 L t) {ι : Type} [Fintype ι] (s : ι → F) (P : w877358 Ω F) :
    v114827 fun b : w267866 L t => w553964 (v807956 s P b.1) := by
  have e : (fun b : w267866 L t => w553964 (v807956 s P b.1)) = fun b : w267866 L t =>
      w553964 (((Finset.univ.image fun i => P.val (s i / P.v901826 ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [w106109]
  rw [e]
  exact w925592 w544947 _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [w030724 Ω F] (hC : w325526) {y : w877358 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem w984586 {a a' : F} (ha : y.v494659 0 a) (ha' : y.v494659 0 a') : y.v494659 0 (a * a') := by
  simpa using y.w058150 hC.w633397 ha ha'

theorem w819442 {a : F} (ha : y.v494659 0 a) (m : ℕ) : y.v494659 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.w133803 hC.w041664 1
  | succ m ih => rw [pow_succ]; exact w984586 hC ih ha

theorem v855644 {a : F} (ha : y.v494659 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 1
  | succ m ih =>
    rw [pow_succ, y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (w819442 hC ha m) ha, ih, pow_succ]

theorem w060751 {u : F} (hu : u ≠ 0) (h : y.v121985 u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.w086193 hC.w701526 (show y.v494659 0 u from (y.w428718 hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.w428718 hu, h] at this
  omega

theorem w528852 {a : F} (ha : a ≠ 0) :
    a / y.v901826 ^ y.v121985 a ≠ 0 ∧ y.v121985 (a / y.v901826 ^ y.v121985 a) = 0 ∧ y.v494659 0 (a / y.v901826 ^ y.v121985 a) := by
  have hπ := y.w211839 hC.w477299
  have w713276 : a / y.v901826 ^ y.v121985 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.v121985 (a / y.v901826 ^ y.v121985 a) = 0 := by
    rw [y.w620740 hC.w633397 ha (zpow_ne_zero _ hπ), y.w674486 hC.w633397 hπ, y.w768506 hC.w477299]
    ring
  exact ⟨w713276, ho, (y.w428718 w713276).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.v494659 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem w402738 {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.v121985 (s i₀) ∧ v807956 s y b = b (y.val (s i₀ / y.v901826 ^ y.v121985 (s i₀))) := by
  have w800715 : low s y = y.v121985 (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.w428718 (div_ne_zero hi h₀), y.w620740 hC.w633397 hi h₀] at h1
    linarith
  refine ⟨w800715, ?_⟩
  have hu := (w528852 (y := y) hC h₀).2.2
  unfold v807956
  rw [w800715]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.v901826 ^ y.v121985 (s i₀) = s i / s i₀ * (s i₀ / y.v901826 ^ y.v121985 (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.v901826 ^ y.v121985 (s i₀)))) (Finset.mem_univ i₀)

theorem w150605 {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (w472461 : 3 * y.v121985 a₃ = 3 * y.v121985 a₁ + y.v121985 a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.v901826 ^ y.v121985 a₁)) ^ 3 * b (y.val (a₂ / y.v901826 ^ y.v121985 a₂)) ≤
      b (y.val (a₃ / y.v901826 ^ y.v121985 a₃)) ^ 3 * b T ^ m := by
  have hπ := y.w211839 hC.w477299
  obtain ⟨hu₁, -, hg₁⟩ := w528852 (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := w528852 (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := w528852 (y := y) hC h₃
  set u₁ := a₁ / y.v901826 ^ y.v121985 a₁
  set w188269 := a₂ / y.v901826 ^ y.v121985 a₂
  set u₃ := a₃ / y.v901826 ^ y.v121985 a₃
  have w736504 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ w736504)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← v759039 V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨w221876, hRb⟩ := (hV _).1 hR
  have w462571 : (y.v901826 ^ y.v121985 a₁) ^ 3 * y.v901826 ^ y.v121985 a₂ = (y.v901826 ^ y.v121985 a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.v901826 ^ y.v121985 a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = w188269 * y.v901826 ^ y.v121985 a₂ := by simp [w188269, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.v901826 ^ y.v121985 a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have w759487 : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * w188269 := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * w188269 * u₃ ^ 3 * algebraMap Ω F T ^ m) * w462571
  have hvm : ∀ {f f' : F}, y.v494659 0 f → y.v494659 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526
  have w783857 : ∀ z : Ω, y.v494659 0 (algebraMap Ω F z) := fun z => y.w133803 hC.w041664 z
  have w573381 := congrArg (fun f => b (y.val f)) w759487
  rw [hvm w221876 (w984586 hC (w819442 hC hg₃ 3) (w819442 hC (w783857 T) m)),
    hvm (w819442 hC hg₃ 3) (w819442 hC (w783857 T) m), v855644 hC hg₃, v855644 hC (w783857 T), hvc,
    hvm (w984586 hC (w819442 hC (w783857 c) 3) (w819442 hC hg₁ 3)) hg₂,
    hvm (w819442 hC (w783857 c) 3) (w819442 hC hg₁ 3), v855644 hC (w783857 c), v855644 hC hg₁, hvc] at w573381
  simp only [map_mul, map_pow] at w573381
  rw [← w573381]
  exact mul_le_of_le_one_left' hRb

end Local

theorem w947957 {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    w553964 x₃ - w553964 x₁ - w553964 x₂ / 3 + m * w553964 T / 3 ≤ w553964 c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold w553964
  push_cast at hl
  linarith

theorem v305056 {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (w713276 : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := w713276
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (v759039 V h0).1 (hmax j hj)⟩

theorem w746181 [w030724 Ω F] (hC : w325526) {y : w877358 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.v494659 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (w157548 : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (v759039 y.R h0).2 ((hC.w130204 Ω F y _).2 ((hV _).1 (w157548 j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end w551207

open w551207 in
theorem w488027 : w255694 := by
  intro k w265582 w574403 L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.w482450
  have w544947 := k.w453110 h
  obtain ⟨⟨w308160, -⟩, w952551⟩ := w574403 L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := w952551 n d hd
  obtain ⟨w857782, w944431, -⟩ := w265582.w607319 L Ω t h
  let φs : w267866 L t → ℝ := fun b => w553964 (v807956 (fun i : d => i.1.s) y b.1)
  let w441644 : w267866 L t → ℝ := fun b => w553964 (v807956 (fun i : d => i.1.g.2) y b.1)
  let w695993 : w267866 L t → ℝ := fun b => w553964 (v807956 (fun q : E.l => q.1) y b.1)
  let w068038 : w267866 L t → ℝ := fun b => w553964 (max 1 (b.1 t))
  have hs : v114827 φs := w528939 w544947 _ y
  have hgs : v114827 w441644 := w528939 w544947 _ y
  have hls : v114827 w695993 := w528939 w544947 _ y
  have hTs : v114827 w068038 := w857782
  have hTm : v463997 w068038 = -1 := w944431
  have w424459 : ∀ {φ ψ : w267866 L t → ℝ}, v114827 φ → v114827 ψ → v114827 (φ + ψ) :=
    fun hφ hψ => w544947.map₂ (· + ·) _ _ (by simp) hφ hψ
  have w426152 : ∀ (a : ℝ) {φ : w267866 L t → ℝ}, v114827 φ → v114827 (a • φ) :=
    fun a φ hφ => w544947.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := w426152 (-1) hs
  have h2 := w426152 (-(1 / 3)) hls
  have h3 := w426152 ((E.k : ℝ) / 3) hTs
  have h12 := w424459 hgs h1
  have w578075 := w424459 h12 h2
  refine ⟨w441644 + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • w695993 + ((E.k : ℝ) / 3) • w068038, w424459 w578075 h3, ?_, ?_⟩
  · have I := w544947.w327158
    have w410163 : v818239 L (fun i : d => i.1.s) t y = -v463997 φs := rfl
    have eg : v818239 L (fun i : d => i.1.g.2) t y = -v463997 w441644 := rfl
    have el : v818239 L (fun q : E.l => q.1) t y = -v463997 w695993 := rfl
    rw [I.add _ _ w578075 h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      w410163, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := w265582.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, w412011, -⟩ := (w265582.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, w215843, hcle⟩ := hμ y (w312554 y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, w095346⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 w308160
    obtain ⟨i₁, hi₁, h₁, w905690, hd₁⟩ := v305056 (w312554 y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := v305056 (w312554 y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, w095346⟩
    obtain ⟨a₂, ha₂, h₂, w721173, hd₂⟩ := v305056 (w312554 y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := w402738 hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, w621764⟩ := w402738 hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, w926460⟩ := w402738 hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.w329091
    have r1 : w592866 d y.R = y.R.valuation i₁.s := w746181 hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have w080042 : v458770 d y.R = y.R.valuation i₃.g.2 := w746181 hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := w746181 hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [w080042, r2] at e2
    have w472461 : 3 * y.v121985 i₃.g.2 = 3 * y.v121985 i₁.s + y.v121985 a₂ := by
      have w573381 : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (w530153 hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 w573381.le
      have hB := (w530153 hC y (pow_ne_zero 3 h₃)).1 w573381.ge
      rw [y.w428718 (pow_ne_zero 3 h₃)] at hA
      rw [y.w428718 (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.w633397 Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.v182947 hC.w633397 h₁, y.v182947 hC.w633397 h₃] at hA hB
      push_cast at hA hB
      omega
    have w895881 : ∃ T : Ω, T ≠ 0 ∧ w731930 t E (w312554 y b.1) = (w312554 y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold w731930
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((w312554 y b.1).valuation_le_one_iff _).2 (w412011 t hbt))]
      · have w846707 : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ w312554 y b.1 := fun hm => hbt (by
          simpa [y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] using ((hVc _).1 hm).2)
        refine ⟨t, w846707, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((w312554 y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, w404670, w895881, w108647⟩ := w895881
    have w615933 : w592866 d (w312554 y b.1) = (w312554 y b.1).valuation i₁.s := w905690
    have w126464 : v458770 d (w312554 y b.1) = (w312554 y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (w312554 y b.1).valuation = (w312554 y b.1).valuation a₂ := w721173
    rw [w615933, w126464, hsl', w895881] at hcle
    have hk := w150605 hC hVc E.k h₁ h₂ h₃ w404670 w472461 hcle
    have locs' : v807956 (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.v901826 ^ y.v121985 i₁.s)) := locs
    have w353818 : v807956 (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.v901826 ^ y.v121985 i₃.g.2)) := w621764
    have w773338 : v807956 (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.v901826 ^ y.v121985 a₂)) := w926460
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.v901826 ^ y.v121985 a)) := fun ha =>
      w987527 b.1 (w060751 hC (w528852 (y := y) hC ha).1 (w528852 (y := y) hC ha).2.1)
    rw [w108647, ← locs', ← w353818, ← w773338] at hk
    have hfin := w947957 E.k (w987527 b.1 hc) (locs' ▸ pos h₁) (w773338 ▸ pos h₂) (w353818 ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, w441644, w695993, w068038]
    linarith

end w439130.w893729.v024315
