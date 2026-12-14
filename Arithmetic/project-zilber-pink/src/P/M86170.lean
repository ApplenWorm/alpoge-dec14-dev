module

public import P.M08508
public import P.M31661
public import P.M52545
public import P.M50030
public import P.M49789
public import P.M62551
public import P.M88747
public import P.M70893
public import P.M89781

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

section Vars
variable {Γ Δ Θ : Type}

theorem w161581 {Λ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Λ} (h : w704569 Z₁ Z₂) (h' : w704569 Z₂ Z₃) :
    w704569 Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem w345284 {Z : w131897 → Γ} {B : w131897 → Δ} {D : w131897 → Θ} (h : Indep Z B) (h' : Indep (v908891 Z B) D) :
    Indep Z (v908891 B D) :=
  (Indep.v084743 (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (w063112.w656511 Z)
    fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem w545128 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, w131897 → Γ α} {G : w131897 → Θ} (h : w369767 (v908891 (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, w743664⟩ := w250976.1 h
  have hs := w063112.w523873 hT (Equiv.piSplitAt α Γ)
  have hs' : w369767 (v908891 (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine w345284 (w250976.1 hs').2.2 (w743664.mono ?_ (w063112.w656511 G))
  intro ω ω' e
  simp only [v908891, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem w810160 {Γ Δ Θ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z : w131897 → Θ} (h₁ : w704569 Z₁ Z) (h₂ : w704569 Z₂ Z) :
    w704569 (v908891 Z₁ Z₂) Z := fun ω ω' e => by
  simp only [v908891, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : v746865}

theorem w732977 {Γ : Type} (Z : w131897 → Γ) : w848504 {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 Z y} where
  zero := ⟨w560912.w745794, (w140289 Z).1.zero⟩
  smul a x hx := ⟨by rw [w560912.w064075, hx.1, mul_zero], (w140289 Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [w560912.w115079, hx.1, hy.1, add_zero], (w140289 Z).1.box x hx.2 y hy.2⟩

theorem w565900 {Γ Δ : Type} {T : w131897 → Γ} {Z : w131897 → Δ} (hT : Loc T) (w512847 : w704569 Z T) (c : ℝ≥0) :
    c • w851296 A.tow058570 Z ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 T y} :=
  (w732977 T).smul c _ ⟨(w386961 (hT.w966344 w512847)).v463997, (w866599 (hT.w966344 w512847)).mono w512847⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, w131897 → Γ α} {Θ : Type} {G : w131897 → Θ}

theorem w380927 (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y}) {r : A.M.F} (hr : w080701.v050344 G r)
    (α : σ) {v u : A.M.F} (w573381 : v ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y})
    (hu : u ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y}) :
    (w381257 Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      w381257 Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, w848504 {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y} := fun β => w732977 (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y}, w521195 z ∧ w080701.v050344 (T β) z :=
    fun β z hz => ⟨w518011 hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using w573381
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (w890687 hT w743664 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : w381257 Finset.univ x₂ = u := by
    rw [w352282.w191323 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have w470091 : ∀ β (z : A.M.F), w080701.v050344 (T β) z → w080701.v050344 (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : w381257 Finset.univ x₁ ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (fun ω α => T α ω) y} :=
    (w732977 _).w381257 fun β _ => ⟨(hx₁ β).1, w470091 β _ (hx₁ β).2⟩
  have e₃ := (w986775 w743664 (w518011 hb.1) (w518011 hu.1)
    (w518011 (by rw [w560912.w115079, hb.1, hu.1, add_zero])) hb.2 (w470091 α u hu.2) hr (w140289 G).1.zero).2.2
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

theorem w040547 {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section w844011
variable {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, w131897 → Γ α} {Θ : Type}
  {G : w131897 → Θ}

theorem w195025 {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y}) {r : A.M.F}
    (hr : w080701.v050344 G r) (hr0 : r.v463997 = 0) (α : σ) {w051217 : Type} {V : w131897 → w051217} {v : A.M.F} (w961853 : v.v463997 = 0)
    (w012497 : w080701.v050344 V v) :
    w381257 Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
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

theorem w094836 (hI : w595660 A) (ℓ : Nat.Primes) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y}) {r : A.M.F}
    (hr : w080701.v050344 G r) (hr0 : r.v463997 = 0) {y : A.M.F} (hy : y.v463997 = 0) (α : σ) {w051217 w026103 : Type}
    {V : w131897 → w051217} {Z : w131897 → w026103} {v : A.M.F} (w573381 : v ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y})
    (w012497 : w080701.v050344 V v) (w512847 : Indep Z (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : w704569 Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * w530770 y (w851296 A.tow058570 Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).v885041
        (w381257 Finset.univ (Function.update x α (v ⊞₂ c • w851296 A.tow058570 Z)) ⊞₂ r)) := by
  rw [← w380927 hT w743664 hx hr α w573381 (w565900 (hT.1 α) hZT c)]
  have hP := w195025 hx hr hr0 α w573381.1 w012497
  by_cases hc : c = 0
  · subst hc
    simp [w360789]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ)).v818032 := (w437213 w512847.1).imp fun _ h => h.v563462 hc'
    have hF : A.F ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ)) = c • w851296 A.tow058570 Z :=
      A.tow058570.scale c _ hc (w437213 w512847.1)
    have hu : w080701.v050344 Z (A.F ((w142571.F (Setoid.ker Z)).v563462 (c : ℝ))) := by
      rw [hF]; exact (w140289 Z).1.smul c _ (w866599 w512847.1)
    have h := w849867 hI ℓ w512847 hp hu hP.2 hP.1 hy
    rwa [hF, w659468] at h

theorem w804517 (hI : w595660 A) (ℓ : Nat.Primes) {w025534 : Type} {B : w036615} {Y : w131897 → w025534} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).v885041 (t • c • B.v480196 A.tow058570)) ((A.pl ℓ).v885041 (t • c • B.top A.tow058570)) =
      t * dist (c • B.v480196 A.tow058570) (c • B.top A.tow058570) := by
  have hL : Loc Y := hB.v807956
  have hn : (w142571.move (↑B.g) (w142571.w747705 ⊤ B.I)).v818032 :=
    w142571.v818032.move (⟨B.I, w142571.w566887 le_top⟩ : (w142571.w747705 ⊤ B.I).v818032) B.g.2
  have w471480 : B.v480196 A.tow058570 = A.F (w142571.move (↑B.g) (w142571.w747705 ⊤ B.I)) :=
    w515599 B.g ⟨B.I, w142571.w566887 le_top⟩
  have w819506 : B.top A.tow058570 = A.F (w142571.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, w903466.v039638]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.v563462 hk'
    have ht' := (w437213 hL).imp fun _ h => h.v563462 hk'
    rw [w471480, w819506, ← A.tow058570.scale _ _ hk hn, ← A.tow058570.scale _ _ hk (w437213 hL), hI ℓ _ _ hn' ht',
      w738729 (A.tow058570.w292090 hn').1, w738729 (A.tow058570.w292090 ht').1,
      A.tow058570.scale _ _ hk hn, A.tow058570.scale _ _ hk (w437213 hL), w903466.v039638]
    push_cast
    ring

theorem w722086 (hI : w595660 A) (ℓ : Nat.Primes) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y}) {r : A.M.F}
    (hr : w080701.v050344 G r) (hr0 : r.v463997 = 0) {y : A.M.F} (hy : y.v463997 = 0) (α : σ) {w051217 w025534 : Type} [Fintype w025534]
    {V : w131897 → w051217} {Y : w131897 → w025534} {v : A.M.F} (w573381 : v ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y})
    (w012497 : w080701.v050344 V v) (w388665 : w369767 Y) (hY : Indep Y (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (w492727 : w704569 Y (T α)) (hyV : w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).v885041
        (w381257 Finset.univ (Function.update x α (v ⊞₂ c • w851296 A.tow058570 Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← w380927 hT w743664 hx hr α w573381 (w565900 (hT.1 α) w492727 c)]
  have hP := w195025 hx hr hr0 α w573381.1 w012497
  set P := w381257 Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, w777230⟩ := w388665.w503276 hY
  have w819506 : B.top A.tow058570 = w851296 A.tow058570 Y := hB.top
  have hsum : c • B.v480196 A.tow058570 ⊞₂ c • B.top A.tow058570 = 0 := w586972 (w352282.v431133 B) c
  have w319911 : ∀ z : A.M.F, w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      w903466.w478944 (c • B.v480196 A.tow058570) (c • B.top A.tow058570) z := fun z hz => by
    have h := w352282.w047611 B.w224517 (w036615.w043260 (hz.v187697 w777230))
    unfold w903466.w478944 at h ⊢
    rw [w659468, w659468]
    linear_combination (c : ℝ) * h
  have w249584 := w319911 P hP.2
  have hon : B.w662836 (B.top A.tow058570) := by
    rw [w819506]; exact (w866599 w388665.1).on hB.ge
  have w371697 : w903466.w478944 (c • B.v480196 A.tow058570) (c • B.top A.tow058570) (c • B.top A.tow058570) := by
    have h := w352282.w044284 hon
    unfold w903466.w478944 at h ⊢
    rw [w335579, w335579]
    linear_combination (c : ℝ) * c * h
  have w408656 : (B.top A.tow058570).v463997 = 0 := by rw [w819506]; exact (w386961 w388665.1).v463997
  have w626197 : (B.v480196 A.tow058570).v463997 = 0 := by
    have h := congrArg w560912.v463997 (w352282.v431133 (W := A.tow058570) B)
    rw [w560912.w115079, w408656, w560912.w745794, add_zero] at h
    exact h
  have w387877 : (P ⊞₂ c • B.top A.tow058570).v463997 = 0 := by
    rw [w560912.w115079, w560912.w064075, hP.1, w408656, mul_zero, add_zero]
  have w595371 := w345585 (A.pl ℓ) w387877 (by rw [w560912.w064075, w626197, mul_zero]) (by rw [w560912.w064075, w408656, mul_zero])
    hy hsum (w804517 hI ℓ hB c) (w478944.box hsum w249584 w371697)
  have e : P ⊞₂ c • B.top A.tow058570 ⊞₂ c • B.v480196 A.tow058570 = P := by
    rw [w478944.v084743 hsum w249584 w371697, w661912 (c • B.top A.tow058570), hsum, w360789]
  have w286368 : w530770 y (c • B.v480196 A.tow058570) = 0 := by
    have h := w352282.w047611 B.w224517 (w036615.w043260 (hyV.v187697 w777230))
    have h0 : w530770 y (w851296 A.tow058570 Y) = 0 := (w075432 hY.symm hyV).2
    unfold w903466.w478944 at h
    rw [w819506, h0, zero_add] at h
    rw [w659468, h, mul_zero]
  rw [e, w286368, add_zero, w819506] at w595371
  exact w595371

theorem w275089 (hI : w595660 A) (ℓ : Nat.Primes) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : w080701.v050344 G r) (hr0 : r.v463997 = 0) {y : A.M.F} (hy : y.v463997 = 0) {w051217 w026103 : σ → Type}
    {V : ∀ α, w131897 → w051217 α} {Z : ∀ α, w131897 → w026103 α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y}) (hV : ∀ α, w080701.v050344 (V α) (x₀ α))
    (w512847 : ∀ α, Indep (Z α) (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, w704569 (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * w530770 y (w851296 A.tow058570 (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).v885041
        (w381257 Finset.univ (fun α => x₀ α ⊞₂ c α • w851296 A.tow058570 (Z α)) ⊞₂ r)) := by
  refine w040547 (fun x => (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α w041679
  set w394176 : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • w851296 A.tow058570 (Z β) else x₀ β
  have hmem : ∀ β, w394176 β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [w394176, hb, ↓reduceIte]
      exact (w732977 _).box _ (hx₀ β) _ (w565900 (hT.1 β) (hZT β) (c β))
    · simp only [w394176, hb, ↓reduceIte]
      exact hx₀ β
  have h := w094836 hI ℓ hT w743664 hmem hr hr0 hy α (hx₀ α) (hV α) (w512847 α) (hZT α) (c α)
  have e : Function.update w394176 α (x₀ α) = w394176 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [w394176, w041679]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem w743786 (hI : w595660 A) (ℓ : Nat.Primes) (hT : w380137 T) (w743664 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : w080701.v050344 G r) (hr0 : r.v463997 = 0) {y : A.M.F} (hy : y.v463997 = 0) {w051217 w025534 : σ → Type}
    [∀ α, Fintype (w025534 α)] {V : ∀ α, w131897 → w051217 α} {Y : ∀ α, w131897 → w025534 α} {v : σ → A.M.F}
    (w573381 : ∀ α, v α ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T α) y}) (hV : ∀ α, w080701.v050344 (V α) (v α))
    (w388665 : ∀ α, w369767 (Y α)) (hY : ∀ α, Indep (Y α) (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (w492727 : ∀ α, w704569 (Y α) (T α))
    (hyV : ∀ α, w080701.v050344 (v908891 (V α) (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).v885041
        (w381257 Finset.univ (fun α => v α ⊞₂ c α • w851296 A.tow058570 (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ v ⊞₂ r)) := by
  have h := w040547 (fun x => (A.pl ℓ).b y ((A.pl ℓ).v885041 (w381257 Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • w851296 A.tow058570 (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α w041679
  set w394176 : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • w851296 A.tow058570 (Y β)
  have hmem : ∀ β, w394176 β ∈ {y : A.M.F | y.v463997 = 0 ∧ w080701.v050344 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [w394176, hb, ↓reduceIte]
      exact w573381 β
    · simp only [w394176, hb, ↓reduceIte]
      exact (w732977 _).box _ (w573381 β) _ (w565900 (hT.1 β) (w492727 β) (c β))
  have h := w722086 hI ℓ hT w743664 hmem hr hr0 hy α (w573381 α) (hV α) (w388665 α) (hY α) (w492727 α) (hyV α) (c α)
  have e : Function.update w394176 α (v α ⊞₂ c α • w851296 A.tow058570 (Y α)) = w394176 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [w394176, w041679]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem w467455 {w960810 : σ → Type} {X : ∀ α, w131897 → w960810 α} {y : A.M.F} (hy : w080701.v050344 (fun ω α => X α ω) y)
    (w029736 : ∀ β, w704569 (X β) (T β)) (α : σ) {w051217 : Type} {V : w131897 → w051217} (w090455 : w704569 (X α) V) :
    w080701.v050344 (v908891 V (v908891 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [v908891, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact w090455 ω ω' e.1
  · exact w029736 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end w844011

end w883580
