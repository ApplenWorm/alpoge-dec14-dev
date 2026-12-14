module
public import P.M71341
public import P.M52545
public import P.M42671

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

theorem w055448 (hI : w595660 h) (p : v921748 L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ w753440 w244285 w805146 w719322 w076431 : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (w753440 α)]
    [∀ α, Fintype (w244285 α)] [∀ α, Fintype (w805146 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, w131897 → Γ₁ α) (Y₀ : ∀ α, w131897 → Γ₂ α) (X : ∀ α, w131897 → w753440 α) (Y' : ∀ α, w131897 → w244285 α)
    (Rx : ∀ α, w131897 → w805146 α) (C : ∀ α, w131897 → w719322 α) (w537404 : ∀ α, w131897 → w076431 α) (G : w131897 → Θ)
    (hU : w369767 (v908891 (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, w704569 (C α) (v908891 (X'' α) (Y₀ α))) (w690237 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, w369767 (v908891 (X α) (Y' α))) (w217373 : ∀ α, w704569 (v908891 (X α) (Y' α)) (v908891 (X'' α) (Y₀ α)))
    (w202983 : ∀ α, w704569 (v908891 (X'' α) (Y₀ α)) (v908891 (X α) (Y' α))) (w736808 : ∀ α, w704569 (w537404 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (w851296 h.W (v908891 (X'' α) (C α))) (w851296 h.W (v908891 (w537404 α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : w521195 y) (hy : v050344 (fun ω α => X α ω) y) {o : ℝ} (w116903 : 0 ≤ o)
    (ho : ∀ α, -o ≤ w530770 y (w851296 h.W (C α))) {r : h.W.M.F} (hr0 : w521195 r) (hr : v050344 G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.v485645 p).b y ((h.v485645 p).v885041 (w392675 h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        w225675 y * (Fintype.card σ * s₀ * φ) ≤
      (h.v485645 p).b y ((h.v485645 p).v885041 (w392675 h.W (fun α => v908891 (w537404 α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.w175832
  set T : ∀ α, w131897 → (Γ₁ α × Γ₂ α) × w805146 α := fun α => v908891 (v908891 (X'' α) (Y₀ α)) (Rx α) with w954161
  have hU' : w369767 (v908891 (fun ω α => T α ω) G) := hU
  obtain ⟨w000959, -, w743664⟩ := w250976.1 hU'
  obtain ⟨w369418, w736504⟩ := w834876.1 w000959
  have w418712 := w545128 hU'
  have w408676 : ∀ α, Indep (v908891 (X'' α) (Y₀ α)) (Rx α) := fun α => (w250976.1 (w369418 α)).2.2
  have w268104 : ∀ α, w704569 (v908891 (X'' α) (Y₀ α)) (T α) := fun α => w063112.w918754 _ _
  have w155419 : ∀ α, w704569 (Rx α) (T α) := fun α => w063112.w240671 _ _
  have w666675 : ∀ α, w704569 (X'' α) (T α) := fun α => w161581 (w063112.w918754 _ _) (w268104 α)
  have w464974 : ∀ α, w704569 (C α) (T α) := fun α => w161581 (hC α) (w268104 α)
  have w877828 : ∀ α, w704569 (X α) (v908891 (X'' α) (Y₀ α)) :=
    fun α => w161581 (w063112.w918754 _ _) (w217373 α)
  have w241037 : ∀ α, w704569 (Y' α) (v908891 (X'' α) (Y₀ α)) :=
    fun α => w161581 (w063112.w240671 _ _) (w217373 α)
  have w539497 : ∀ α, w704569 (X α) (T α) := fun α => w161581 (w877828 α) (w268104 α)
  have w227490 : ∀ α, w704569 (Y' α) (T α) := fun α => w161581 (w241037 α) (w268104 α)
  have w362909 : ∀ α, w704569 (w537404 α) (T α) := fun α => w161581 (w736808 α) (w539497 α)
  have w834164 : ∀ α, w704569 (w537404 α) (v908891 (X'' α) (Y₀ α)) := fun α => w161581 (w736808 α) (w877828 α)
  have hL : ∀ α, Loc (T α) := fun α => (w369418 α).1
  have i₁ : ∀ α, Indep (C α) (v908891 (X'' α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    w345284 (w690237 α) ((w418712 α).mono (w810160 (w464974 α) (w666675 α)) (w063112.w656511 _))
  have w157515 : ∀ α, Indep (X α) (Y' α) := fun α => (w250976.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (v908891 (X α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    w345284 (w157515 α).symm ((w418712 α).mono (w810160 (w227490 α) (w539497 α)) (w063112.w656511 _))
  have i₄ : ∀ α, Indep (Rx α)
      (v908891 (v908891 (X'' α) (Y₀ α)) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    w345284 (w408676 α).symm ((w418712 α).mono (w810160 (w155419 α) (w268104 α)) (w063112.w656511 _))

  set a : σ → h.W.M.F := fun α => s α • w851296 h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • w851296 h.W (w537404 α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z} :=
    fun α => w883580.Field.v690086.w565900 (hL α) (w666675 α) (s α)
  have w573381 : ∀ α, v α ∈ {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z} :=
    fun α => w883580.Field.v690086.w565900 (hL α) (w362909 α) (s α)
  have w611282 : ∀ α, w080701.v050344 (X'' α) (a α) :=
    fun α => (w140289 _).1.smul _ _ (w866599 ((hL α).w966344 (w666675 α)))
  have w992246 : ∀ α, w080701.v050344 (X α) (v α) :=
    fun α => ((w140289 _).1.smul _ _ (w866599 ((hL α).w966344 (w362909 α)))).mono (w736808 α)
  have w734758 : ∀ α, w080701.v050344 (v908891 (X'' α) (Y₀ α)) (v α) :=
    fun α => ((w140289 _).1.smul _ _ (w866599 ((hL α).w966344 (w362909 α)))).mono (w834164 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ x ⊞₂ r)) with hψ
  have s₁ := w883580.Field.v690086.w275089 hI p w736504 w743664 hr hr0 hy0 ha w611282 i₁ w464974 s
  have w507133 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * w530770 y (w851296 h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * w530770 y (w851296 h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • w851296 h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • w851296 h.W (Y' α)
  have hac : ∀ α, ac α = s α • w851296 h.W (v908891 (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(w878789 (w690237 α).symm).1, w658576]
  have he : ∀ α, e α = s α • w851296 h.W (v908891 (w537404 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(w878789 ((w157515 α).mono (w736808 α) (w063112.w656511 _))).1, w658576]
  have hK : ∀ α, w848504 {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z} := fun α => w883580.Field.v690086.w732977 _
  have w034401 : ∀ α, ac α ∈ {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (w883580.Field.v690086.w565900 (hL α) (w464974 α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z} :=
    fun α => (hK α).box _ (w573381 α) _ (w883580.Field.v690086.w565900 (hL α) (w227490 α) (s α))
  have w230904 : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | w521195 z ∧ w080701.v050344 (T α) z}) →
      (w381257 Finset.univ x ⊞₂ r).v463997 = 0 := fun x hx => by
    rw [w560912.w115079, ((w883580.Field.v690086.w732977 (h := h) (fun ω α => T α ω)).w381257 (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.v463997, hr0.v463997, add_zero]
  have hdist : dist (w381257 Finset.univ ac ⊞₂ r) (w381257 Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w121177 _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, w903466.v039638]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := w476720 (h.v485645 p) hy0.v463997 hy0.v463997 (w230904 ac w034401) (w230904 e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ w225675 y := dist_nonneg
  have s₂' : ψ ac - w225675 y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := w883580.Field.v690086.w743786 hI p w736504 w743664 hr hr0 hy0 w573381 w992246 (fun α => w063112.w949131 (hXY α)) i₃ w227490
    (fun α => w883580.Field.v690086.w467455 hy w539497 α (w063112.w656511 _)) s
  have s₄ := w883580.Field.v690086.w275089 hI p w736504 w743664 hr hr0 hy0 w573381 w734758 i₄ w155419 s
  have w330464 : ∑ α, (s α : ℝ) * w530770 y (w851296 h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := w883580.Field.v690086.w467455 (h := h) (G := G) hy w539497 α (w877828 α)
    have hip := w075432 (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have w890221 : (fun α => v α ⊞₂ s α • w851296 h.W (Rx α)) =
      fun α => s α • w851296 h.W (v908891 (w537404 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(w878789 ((w408676 α).mono (w834164 α) (w063112.w656511 _))).1, w658576]
  rw [w890221, w330464, add_zero] at s₄
  have w783954 : w392675 h.W X'' s = w381257 Finset.univ a := rfl
  have w654612 : w392675 h.W (fun α => v908891 (w537404 α) (Rx α)) s =
      w381257 Finset.univ fun α => s α • w851296 h.W (v908891 (w537404 α) (Rx α)) := rfl
  rw [w783954, w654612]
  change ψ a - _ - _ ≤ ψ (fun α => s α • w851296 h.W (v908891 (w537404 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * w530770 y (w851296 h.W (C α)) ≤ ψ ac := s₁
  have w622901 : ψ e ≤ ψ v := s₃
  linarith

end w883580.Field.v690086
