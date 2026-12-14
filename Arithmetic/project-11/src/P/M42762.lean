module

public import P.M30734
public import P.M82390

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560

section Prod
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def w668941 (x : (w131897 → Γ) → W.M.F) (y : (w131897 → Δ) → W.M.F) (e : w131897 → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem w477848 {e : w131897 → Γ × Δ} (he : w369767 e) :
    w369767 (Prod.fst ∘ e) ∧ w369767 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := w250976.1 he

variable [W.IsDense]
theorem w973160 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : w762319 x) (hy : w762319 y) {e : w131897 → Γ}
    {e' : w131897 → Δ} (he : w369767 (v908891 e e')) : w521195 (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := w250976.1 he
  (w025576 i (hx.w252960 e u) (hx.eqv.v062926 u) (hy.eqv.v062926 u')).2 (hy.w252960 e' u')
omit [W.IsDense] in
theorem w297391 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : w131897 → Γ}
    {e' : w131897 → Δ} (he : w369767 (v908891 e e')) : v050344 (v908891 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := w250976.1 he
  (w140289 _).1.box _ ((hx.v062926 u).mono (w918754 e e')) _ ((hy.v062926 u').mono (w240671 e e'))

theorem w049837 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : w762319 x) (hy : w762319 y) : w762319 (w668941 x y) where
  eqv g e he := by
    rw [w668941, w497732, hx.eqv g _ (w477848 he).1, hy.eqv g _ (w477848 he).2.1]; rfl
  w252960 e he := w973160 hx hy he
omit [W.IsDense] in
theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  w252960 e he := (hx.w252960 e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem w629799 {x x' : (w131897 → Γ) → W.M.F} {y y' : (w131897 → Δ) → W.M.F} (hx : w762319 x) (hx' : w762319 x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (w668941 x y) (w668941 x' y') := by
  have w573246 : ∀ e e', w369767 (v908891 e e') → w668941 x y e ⊞₂ w668941 x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      w369767 (v908891 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ w369767 (v908891 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := w477848 (he.comp (w546029 (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change w369767 (v908891 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change w369767 (v908891 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(w986775 i (hx.w252960 _ (w477848 u).1) (hx'.w252960 _ (w477848 u).2.1) (w973160 hx hx' u)
      ((hx.eqv.v062926 (w477848 u).1).mono (w733382 _ _)) ((hx'.eqv.v062926 (w477848 u).2.1).mono (w733382 _ _))
      ((hy.v062926 (w477848 u').1).mono (w733382 _ _))
      ((hy'.v062926 (w477848 u').2.1).mono (w733382 _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := w250976.1 he
  have sh := Indep.w381272 u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, w188269⟩ := w573246 e e' he
  rw [e₂, (w573246 (fun ω => e ω + e' ω) e' (w250976.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ w188269]
  rfl

theorem w345695.w668941 {θ : ℝ≥0} {M P : (w131897 → Γ) → W.M.F} {M' P' : (w131897 → Δ) → W.M.F} (h : w345695 θ M P)
    (h' : w345695 θ M' P') : w345695 θ (w668941 M M') (w668941 P P') := by
  have top : ∀ e : w131897 → Γ × Δ, w369767 e → w352282.w668941 (fun e => θ • w851296 W e) (fun e => θ • w851296 W e) e = θ • w851296 W e :=
    fun e he => by rw [w352282.w668941, ← w658576, ← (w878789 (w477848 he).2.2).1]; rfl
  refine ⟨w049837 h.w830720 h'.w830720, w049837 h.w716020 h'.w716020, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := w477848 he
    rw [← top e he, w352282.w668941, w352282.w668941, w352282.w668941, ← h.sum _ u, ← h'.sum _ u']
    exact (w986775 i (h.w716020.w252960 _ u) (h.w830720.w252960 _ u) (h.sum _ u ▸ (w386961 u.1).smul θ) (h.w716020.eqv.v062926 u)
      (h.w830720.eqv.v062926 u) (h'.w716020.eqv.v062926 u') (h'.w830720.eqv.v062926 u')).2.2
  · beta_reduce
    rw [← top e' (w477848 he).2.1]
    exact w629799 h.w830720 (w238697 w236607 θ) h'.w830720.eqv (w238697 w236607 θ).eqv h.le h'.le e e' he
  · rw [w352282.w668941, w352282.w668941, ← h.neg _ (w477848 he).1, ← h'.neg _ (w477848 he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}
def w697364 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (w510632 n)
def v132842 (c c' : ZMod p) (L L' : w131897 → ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω =>
  (w697364 p n).symm (c • w697364 p n (L ω) + c' • w697364 p n (L' ω))

theorem w852800 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : w117678 p i ((w697364 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((w697364 p n).apply_symm_apply v) ⟨i, hi⟩
theorem w531014 (c c' : ZMod p) (L L' : w131897 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    w117678 p i ∘ v132842 c c' L L' = fun ω => c * w117678 p i (L ω) + c' * w117678 p i (L' ω) :=
  funext fun _ => w852800 _ hi
theorem w500738 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w369767 (v908891 (v132842 c c' L L') L') :=
  w879404 h (f := fun x => ((w697364 p n).symm (c • w697364 p n x.1 + c' • w697364 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (w697364 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((w697364 p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem w160262 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : w131897 → Γ} {e' : w131897 → Δ} (h : w369767 (v908891 e e')) :
    w369767 (v908891 e' e) := w879404 h Prod.swap_bijective
theorem w143573 {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) {i : ℕ} (hi : i < n) :
    w369767 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := w250976.1 h
  w250976.2 ⟨u.comp (w898873 hi), u'.comp (w898873 hi), ind.mono (w733382 _ _) (w733382 _ _)⟩
theorem w037973 {Γ : Type} [Fintype Γ] {e e' : w131897 → Γ} (h : w369767 (v908891 e e')) :
    w369767 fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (w546029 (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : v873289 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : w131897 → ZMod (p ^ n)}
theorem w903928 {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.w173384 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.w173384 γ' e' = D.w173384 γ e ⊞₂ D.w173384 γ' e' := by
  obtain ⟨u, u', i⟩ := w250976.1 he
  have sh := Indep.w381272 u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).v246168 (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (w250976.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.v791575 hγ u hc] using this

theorem w462269 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i)) (h : w369767 (v908891 L L')) :
    w901719 D n γ L ⊞₂ w901719 D n γ' L' =
      w381257 (Finset.range n) fun i => D.w173384 (γ i) (w117678 p i ∘ L) ⊞₂ D.w173384 (γ' i) (w117678 p i ∘ L') := by
  have u := h.comp (w546029 (((w697364 p n).prodCongr (w697364 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => w117678 p i ∘ L) fun i => w117678 p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact w761187 flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem w561969 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : w369767 (v908891 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : w901719 D n γ (v132842 c c' L L') ⊞₂ w901719 D n γ' L' = w901719 D n γ L ⊞₂ w901719 D n γ' L' := by
  rw [w462269 D hγ hγ' h, w462269 D hγ hγ' (w500738 hc c' h)]
  refine w660159 fun i hi => ?_
  rw [w531014 c c' L L' (Finset.mem_range.1 hi)]
  exact w903928 D (hγ i) (hγ' i) (hle i) (w143573 h (Finset.mem_range.1 hi)) hc c'

theorem w057658 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : w369767 L) : w901719 D n γ L = w901719 D n γ' L := by
  refine w660159 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (w898873 (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.w550038.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem w245494 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : w369767 L) :
    w901719 D n (fun i => if i = m then a else 0) L = D.w173384 a (w117678 p m ∘ L) := by
  rw [w901719, w191323 (Finset.mem_range.2 hm) fun i hi w713276 => by
    rw [ite_eq_right w713276, D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem w217297 (hL : w369767 L) : w901719 D n 0 L = 0 :=
  w131576 fun _ hi => D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))

theorem w225049 (θ : ℝ≥0) (hL : w369767 L) : w901719 D n (fun _ _ => θ) L = θ • w851296 W L := by
  have one : ∀ _ : ℕ, w485894 p 1 := fun _ => w485894.const 1
  rw [← w918709 (D := D) hL, ← (w625531 one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem w543219 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i)) (hδ : ∀ i, w485894 p (δ i))
    (w472162 : ∀ i, w485894 p (δ' i)) (h : w369767 (v908891 L L')) :
    w901719 D n (γ + δ) L ⊞₂ w901719 D n (γ' + δ') L' =
      (w901719 D n γ L ⊞₂ w901719 D n γ' L') ⊞₂ (w901719 D n δ L ⊞₂ w901719 D n δ' L') ∧
    w530770 (w901719 D n γ L ⊞₂ w901719 D n γ' L') (w901719 D n δ L ⊞₂ w901719 D n δ' L') =
      w530770 (w901719 D n γ L) (w901719 D n δ L) + w530770 (w901719 D n γ' L') (w901719 D n δ' L') := by
  obtain ⟨u, u', i⟩ := w250976.1 h
  have e := (w625531 (D := D) hγ hδ 1 u).1
  have := w986775 i ((w309439 hγ).w252960 L u) ((w309439 hδ).w252960 L u)
    (e ▸ (w309439 (γ := γ + δ) fun i => (hγ i).add (hδ i)).w252960 L u) ((w309439 (D := D) hγ).eqv.v062926 u)
    ((w309439 (D := D) hδ).eqv.v062926 u) ((w309439 (D := D) hγ').eqv.v062926 u') ((w309439 (D := D) w472162).eqv.v062926 u')
  exact ⟨by rw [this.2.2, e, (w625531 hγ' w472162 1 u').1], this.2.1⟩

def w750049 (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0) (e : w131897 → Fin n → ZMod p) : W.M.F := w901719 D n γ ((w697364 p n).symm ∘ e)

theorem w438213 (hγ : ∀ i, w485894 p (γ i)) : w762319 (w750049 (n := n) D γ) :=
  ⟨(w309439 hγ).eqv.comp (w546029 _), fun _ he => (w309439 hγ).w252960 _ (he.comp (w546029 _))⟩

theorem w419344 (hγ : ∀ i, w485894 p (γ i)) (θ : ℝ≥0) :
    w345695 θ (w750049 (n := n) D (γ ⊓ fun _ _ => θ)) (w750049 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, w485894 p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, w485894 p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (w485894.const θ).v121055 (hγ i).1
  have top : ∀ e : w131897 → Fin n → ZMod p, w369767 e → w901719 D n (fun _ _ => θ) ((w697364 p n).symm ∘ e) = θ • w851296 W e :=
    fun e he => by
      rw [w225049 D θ (he.comp (w546029 _)),
        w715882 (w733382 e _) fun _ _ h => (w697364 p n).symm.injective h]
  refine ⟨w438213 D hM, w438213 D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [w750049, w750049, ← (w625531 hP hM 1 (he.comp (w546029 _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := w561969 D (L := (w697364 p n).symm ∘ e) (L' := (w697364 p n).symm ∘ e') hM (fun _ => w485894.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (w546029 ((w697364 p n).symm.prodCongr (w697364 p n).symm))) one_ne_zero 1
    rwa [top e' (w477848 he).2.1, show v132842 1 1 ((w697364 p n).symm ∘ e) ((w697364 p n).symm ∘ e') =
      (w697364 p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [v132842]] at this
  · refine w660159 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.v791575 (hM i) ((he.comp (w546029 (w697364 p n).symm)).comp (w898873 hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [w852800 _ hi]

end w357961.w080701.w352282
