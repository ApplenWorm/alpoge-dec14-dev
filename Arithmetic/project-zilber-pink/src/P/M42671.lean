module
public import P.M59638
public import P.M71341
public import P.M19620
public import P.M51880
import P.M81169
public import P.M86170
public import P.M31661
public import P.M52545
public import P.M50030
public import P.M49789
public import P.M62551
public import P.M88747
public import P.M70893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : v166225 L}

theorem w732977 {Γ : Type} (Z : w131897 → Γ) : w848504 {y : h.W.M.F | w521195 y ∧ w080701.v050344 Z y}  where
  zero := ⟨w368836.w019281, (w140289 Z).1.zero⟩
  smul a x hx := ⟨h.w038301.2.2 a x hx.1, (w140289 Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.w038301.2.1 x y hx.1 hy.1, (w140289 Z).1.box x hx.2 y hy.2⟩

theorem w565900 {Γ Δ : Type} {T : w131897 → Γ} {Z : w131897 → Δ} (hT : Loc T) (w512847 : w704569 Z T) (c : ℝ≥0) :
    c • w851296 h.W Z ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 T y} :=
  (w732977 (h := h) T).smul c _ ⟨w386961 (hT.w966344 w512847), (w866599 (hT.w966344 w512847)).mono w512847⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, w131897 → Γ α} {Θ : Type} {G : w131897 → Θ}

theorem w380927 (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y}) {r : h.W.M.F} (hr : w080701.v050344 G r)
    (α : σ) {v u : h.W.M.F} (w573381 : v ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y})
    (hu : u ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y}) :
    (w381257 Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      w381257 Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.w175832
  set x₁ := Function.update x α v
  have hK : ∀ β, w848504 {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y} := fun β => w732977 (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y}, w521195 z ∧ w080701.v050344 (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using w573381
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (w890687 hT w743664 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : w381257 Finset.univ x₂ = u := by
    rw [w352282.w191323 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have w470091 : ∀ β (z : h.W.M.F), w080701.v050344 (T β) z → w080701.v050344 (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : w381257 Finset.univ x₁ ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (fun ω α => T α ω) y} :=
    (w732977 _).w381257 fun β _ => ⟨(hx₁ β).1, w470091 β _ (hx₁ β).2⟩
  have e₃ := (w986775 w743664 hb.1 hu.1 (h.w038301.2.1 _ _ hb.1 hu.1) hb.2 (w470091 α u hu.2) hr
    (w140289 G).1.zero).2.2
  rw [w360789, w360789] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, w360789]

end Cone

section w844011
variable {h : v166225 L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, w131897 → Γ α} {Θ : Type}
  {G : w131897 → Θ}

theorem w195025 {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y}) {r : h.W.M.F}
    (hr : w080701.v050344 G r) (hr0 : w521195 r) (α : σ) {w051217 : Type} {V : w131897 → w051217} {v : h.W.M.F} (w961853 : w521195 v)
    (w012497 : w080701.v050344 V v) :
    w381257 Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | w521195 y ∧ w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (w732977 _).box _ ((w732977 _).w381257 fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨w961853, w012497.mono (w063112.w918754 _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [v908891, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [v908891, Prod.mk.injEq] at e
    exact e.2.2

theorem w094836 (hI : w595660 h) (p : v921748 L) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y}) {r : h.W.M.F}
    (hr : w080701.v050344 G r) (hr0 : w521195 r) {y : h.W.M.F} (hy : w521195 y) (α : σ) {w051217 w026103 : Type}
    {V : w131897 → w051217} {Z : w131897 → w026103} {v : h.W.M.F} (w573381 : v ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y})
    (w012497 : w080701.v050344 V v) (w512847 : Indep Z (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : w704569 Z (T α)) (c : ℝ≥0) :
    (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * w530770 y (w851296 h.W Z) ≤
      (h.v485645 p).b y ((h.v485645 p).v885041
        (w381257 Finset.univ (Function.update x α (v ⊞₂ c • w851296 h.W Z)) ⊞₂ r)) := by
  rw [← w380927 hT w743664 hx hr α w573381 (w565900 (hT.1 α) hZT c)]
  have hP := w195025 hx hr hr0 α w573381.1 w012497
  by_cases hc : c = 0
  · subst hc
    simp [w360789]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ)).v818032 := (w437213 w512847.1).imp fun _ hq => hq.v563462 hc'
    have hF : h.W.F ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ)) = c • w851296 h.W Z :=
      h.W.scale c _ hc (w437213 w512847.1)
    have hu : w080701.v050344 Z (h.W.F ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ))) := by
      rw [hF]; exact (w140289 Z).1.smul c _ (w866599 w512847.1)
    have hr' := w849867 hI p w512847 hp hu hP.2 hP.1.v463997 hy.v463997
    rwa [hF, w659468] at hr'

theorem w804517 (hI : w595660 h) (p : v921748 L) {w025534 : Type} {B : w036615} {Y : w131897 → w025534} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.v485645 p).v885041 (t • c • B.v480196 h.W)) ((h.v485645 p).v885041 (t • c • B.top h.W)) =
      t * dist (c • B.v480196 h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.v807956
  have hn : (w142571.move (↑B.g) (w142571.w747705 ⊤ B.I)).v818032 :=
    w142571.v818032.move (⟨B.I, w142571.w566887 le_top⟩ : (w142571.w747705 ⊤ B.I).v818032) B.g.2
  have w471480 : B.v480196 h.W = h.W.F (w142571.move (↑B.g) (w142571.w747705 ⊤ B.I)) :=
    w515599 B.g ⟨B.I, w142571.w566887 le_top⟩
  have w819506 : B.top h.W = h.W.F (w142571.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, w903466.v039638]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.v563462 hk'
    have ht' := (w437213 hL).imp fun _ hq => hq.v563462 hk'
    rw [w471480, w819506, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (w437213 hL), hI p _ _ hn' ht',
      w738729 (h.W.w292090 hn').1, w738729 (h.W.w292090 ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (w437213 hL), w903466.v039638]
    push_cast
    ring

theorem w722086 (hI : w595660 h) (p : v921748 L) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y}) {r : h.W.M.F}
    (hr : w080701.v050344 G r) (hr0 : w521195 r) {y : h.W.M.F} (hy : w521195 y) (α : σ) {w051217 w025534 : Type} [Fintype w025534]
    {V : w131897 → w051217} {Y : w131897 → w025534} {v : h.W.M.F} (w573381 : v ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y})
    (w012497 : w080701.v050344 V v) (w388665 : w369767 Y) (hY : Indep Y (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (w492727 : w704569 Y (T α)) (hyV : w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.v485645 p).b y ((h.v485645 p).v885041
        (w381257 Finset.univ (Function.update x α (v ⊞₂ c • w851296 h.W Y)) ⊞₂ r)) ≤
      (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.w175832
  rw [← w380927 hT w743664 hx hr α w573381 (w565900 (hT.1 α) w492727 c)]
  have hP := w195025 hx hr hr0 α w573381.1 w012497
  set P := w381257 Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, w777230⟩ := w388665.w503276 hY
  have w819506 : B.top h.W = w851296 h.W Y := hB.top
  have hsum : c • B.v480196 h.W ⊞₂ c • B.top h.W = 0 := w586972 (w352282.v431133 B) c
  have w319911 : ∀ z : h.W.M.F, w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      w903466.w478944 (c • B.v480196 h.W) (c • B.top h.W) z := fun z hz => by
    have hq := w352282.w047611 B.w224517 (w036615.w043260 (hz.v187697 w777230))
    unfold w903466.w478944 at hq ⊢
    rw [w659468, w659468]
    linear_combination (c : ℝ) * hq
  have w249584 := w319911 P hP.2
  have hon : B.w662836 (B.top h.W) := by
    rw [w819506]; exact (w866599 w388665.1).on hB.ge
  have w371697 : w903466.w478944 (c • B.v480196 h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := w352282.w044284 hon
    unfold w903466.w478944 at hq ⊢
    rw [w335579, w335579]
    linear_combination (c : ℝ) * c * hq
  have w408656 : (B.top h.W).v463997 = 0 := by rw [w819506]; exact (w386961 w388665.1).v463997
  have w626197 : (B.v480196 h.W).v463997 = 0 := by
    have hq := congrArg w560912.v463997 (w352282.v431133 (W := h.W) B)
    rw [w560912.w115079, w408656, w560912.w745794, add_zero] at hq
    exact hq
  have w387877 : (P ⊞₂ c • B.top h.W).v463997 = 0 := by
    rw [w560912.w115079, w560912.w064075, hP.1.v463997, w408656, mul_zero, add_zero]
  have w595371 := w345585 (h.v485645 p) w387877 (by rw [w560912.w064075, w626197, mul_zero])
    (by rw [w560912.w064075, w408656, mul_zero]) hy.v463997 hsum (w804517 hI p hB c) (w478944.box hsum w249584 w371697)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.v480196 h.W = P := by
    rw [w478944.v084743 hsum w249584 w371697, w661912 (c • B.top h.W), hsum, w360789]
  have w286368 : w530770 y (c • B.v480196 h.W) = 0 := by
    have hq := w352282.w047611 B.w224517 (w036615.w043260 (hyV.v187697 w777230))
    have h0 : w530770 y (w851296 h.W Y) = 0 := (w075432 hY.symm hyV).2
    unfold w903466.w478944 at hq
    rw [w819506, h0, zero_add] at hq
    rw [w659468, hq, mul_zero]
  rw [e, w286368, add_zero, w819506] at w595371
  exact w595371

theorem w275089 (hI : w595660 h) (p : v921748 L) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : w080701.v050344 G r) (hr0 : w521195 r) {y : h.W.M.F} (hy : w521195 y) {w051217 w026103 : σ → Type}
    {V : ∀ α, w131897 → w051217 α} {Z : ∀ α, w131897 → w026103 α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y}) (hV : ∀ α, w080701.v050344 (V α) (x₀ α))
    (w512847 : ∀ α, Indep (Z α) (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, w704569 (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * w530770 y (w851296 h.W (Z α)) ≤
      (h.v485645 p).b y ((h.v485645 p).v885041
        (w381257 Finset.univ (fun α => x₀ α ⊞₂ c α • w851296 h.W (Z α)) ⊞₂ r)) := by
  refine w040547 (fun x => (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α w041679
  set w394176 : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • w851296 h.W (Z β) else x₀ β
  have hmem : ∀ β, w394176 β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [w394176, hb, ↓reduceIte]
      exact (w732977 _).box _ (hx₀ β) _ (w565900 (hT.1 β) (hZT β) (c β))
    · simp only [w394176, hb, ↓reduceIte]
      exact hx₀ β
  have hs := w094836 hI p hT w743664 hmem hr hr0 hy α (hx₀ α) (hV α) (w512847 α) (hZT α) (c α)
  have e : Function.update w394176 α (x₀ α) = w394176 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [w394176, w041679]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem w743786 (hI : w595660 h) (p : v921748 L) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : w080701.v050344 G r) (hr0 : w521195 r) {y : h.W.M.F} (hy : w521195 y) {w051217 w025534 : σ → Type}
    [∀ α, Fintype (w025534 α)] {V : ∀ α, w131897 → w051217 α} {Y : ∀ α, w131897 → w025534 α} {v : σ → h.W.M.F}
    (w573381 : ∀ α, v α ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T α) y}) (hV : ∀ α, w080701.v050344 (V α) (v α))
    (w388665 : ∀ α, w369767 (Y α)) (hY : ∀ α, Indep (Y α) (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (w492727 : ∀ α, w704569 (Y α) (T α))
    (hyV : ∀ α, w080701.v050344 (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.v485645 p).b y ((h.v485645 p).v885041
        (w381257 Finset.univ (fun α => v α ⊞₂ c α • w851296 h.W (Y α)) ⊞₂ r)) ≤
      (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ v ⊞₂ r)) := by
  have hs := w040547 (fun x => (h.v485645 p).b y ((h.v485645 p).v885041 (w381257 Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • w851296 h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α w041679
  set w394176 : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • w851296 h.W (Y β)
  have hmem : ∀ β, w394176 β ∈ {y : h.W.M.F | w521195 y ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [w394176, hb, ↓reduceIte]
      exact w573381 β
    · simp only [w394176, hb, ↓reduceIte]
      exact (w732977 _).box _ (w573381 β) _ (w565900 (hT.1 β) (w492727 β) (c β))
  have hk := w722086 hI p hT w743664 hmem hr hr0 hy α (w573381 α) (hV α) (w388665 α) (hY α) (w492727 α) (hyV α) (c α)
  have e : Function.update w394176 α (v α ⊞₂ c α • w851296 h.W (Y α)) = w394176 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [w394176, w041679]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem w467455 {w960810 : σ → Type} {X : ∀ α, w131897 → w960810 α} {y : h.W.M.F} (hy : w080701.v050344 (fun ω α => X α ω) y)
    (w029736 : ∀ β, w704569 (X β) (T β)) (α : σ) {w051217 : Type} {V : w131897 → w051217} (w090455 : w704569 (X α) V) :
    w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [v908891, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact w090455 ω ω' e.1
  · exact w029736 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end w844011

end w883580.Field.v690086
