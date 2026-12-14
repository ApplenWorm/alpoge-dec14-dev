module

public import P.M30734

public import P.M92508

namespace w357961.w534253.w357961.w080701.w352282.w062227
export _root_.w357961.w080701.w352282.w062227 (w573246)
end w357961.w534253.w357961.w080701.w352282.w062227
namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (w345695 w761187 w660159 w191323 w131576 w733382)
export _root_.w357961.w080701.w352282 (w918754 w240671 w879404)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w898873 w510632 v777704)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282

open w903466 v767560

section Prod

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def w668941 (x : (w131897 → Γ) → W.M.F) (y : (w131897 → Δ) → W.M.F) (e : w131897 → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem w477848 {e : w131897 → Γ × Δ} (he : w369767 e) :
    w369767 (Prod.fst ∘ e) ∧ w369767 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  w250976.1 he

variable [W.IsDense]

theorem w973160 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : w762319 x) (hy : w762319 y)
    {e : w131897 → Γ} {e' : w131897 → Δ} (he : w369767 (v908891 e e')) : w521195 (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := w250976.1 he
  (w025576 ind (hx.w252960 e u) (hx.eqv.v062926 u) (hy.eqv.v062926 u')).2 (hy.w252960 e' u')

omit [W.IsDense] in
theorem w297391 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : w131897 → Γ} {e' : w131897 → Δ} (he : w369767 (v908891 e e')) :
    v050344 (v908891 e e') (x e ⊞₂ y e') := fun g hg => by
  rw [w497732, hx.v062926 (w250976.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.v062926 (w250976.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem w049837 {x : (w131897 → Γ) → W.M.F} {y : (w131897 → Δ) → W.M.F} (hx : w762319 x) (hy : w762319 y) :
    w762319 (w668941 x y) :=
  ⟨fun g E hE => by
    rw [w668941, w668941, w497732, hx.eqv g _ (w477848 hE).1, hy.eqv g _ (w477848 hE).2.1]; rfl,
    fun E hE => w973160 hx hy hE⟩

omit [W.IsDense] in
theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.w252960 E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem w449406 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : w131897 → Γ}
    (h : w369767 (v908891 E E')) : w369767 (v908891 (fun ω => E ω + E' ω) E') :=
  w879404 h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem w629799 {x x' : (w131897 → Γ) → W.M.F} {y y' : (w131897 → Δ) → W.M.F} (hx : w762319 x)
    (hx' : w762319 x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (w668941 x y) (w668941 x' y') := by
  intro E E' hE
  have all : w369767 (v908891 (v908891 (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (v908891 (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (w546029 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := w250976.1 all
  have prod := fun {a : w131897 → Γ} {c : w131897 → Δ} (ha : w369767 (v908891 a (Prod.fst ∘ E')))
      (hc : w369767 (v908891 c (Prod.snd ∘ E'))) (fa : w704569 a (v908891 (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (w249014 : w704569 c (v908891 (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (w986775 ind (hx.w252960 _ (w250976.1 ha).1) (hx'.w252960 _ (w250976.1 u).2.1)
      (w973160 hx hx' ha) ((hx.eqv.v062926 (w250976.1 ha).1).mono fa)
      ((hx'.eqv.v062926 (w250976.1 u).2.1).mono (w240671 _ _))
      ((hy.v062926 (w250976.1 hc).1).mono w249014)
      ((hy'.v062926 (w250976.1 u').2.1).mono (w240671 _ _))).2.2
  have l := prod (w449406 u) (w449406 u')
    (w733382 _ fun c : Γ × Γ => c.1 + c.2) (w733382 _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (w918754 _ _) (w918754 _ _)
  simp only [w668941] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem w345695.w668941 {θ : ℝ≥0} {M P : (w131897 → Γ) → W.M.F} {M' P' : (w131897 → Δ) → W.M.F}
    (h : w345695 θ M P) (h' : w345695 θ M' P') : w345695 θ (w668941 M M') (w668941 P P') := by
  have w001209 : ∀ e : w131897 → Γ × Δ, w369767 e →
      w352282.w668941 (fun e => θ • w851296 W e) (fun e => θ • w851296 W e) e = θ • w851296 W e :=
    fun e he => by
    rw [w352282.w668941, ← w658576, ← (w878789 (w477848 he).2.2).1]; rfl
  refine ⟨w049837 h.w830720 h'.w830720, w049837 h.w716020 h'.w716020, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := w477848 he
    rw [← w001209 e he, w352282.w668941, w352282.w668941, w352282.w668941, (w986775 ind (h.w716020.w252960 _ u)
      (h.w830720.w252960 _ u) (h.sum _ u ▸ (w386961 u.1).smul θ) (h.w716020.eqv.v062926 u) (h.w830720.eqv.v062926 u)
      (h'.w716020.eqv.v062926 u') (h'.w830720.eqv.v062926 u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (w250976.1 hE).2.1
    show _ ⊞₂ θ • w851296 W E' = _ ⊞₂ θ • w851296 W E'
    rw [← w001209 _ u', w629799 h.w830720 (w238697 w236607 θ) h'.w830720.eqv (w238697 w236607 θ).eqv h.le h'.le
      E E' hE, w001209 _ u']
  · simp only [w352282.w668941]; rw [← h.neg _ (w477848 he).1, ← h'.neg _ (w477848 he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w697364 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (w510632 n)

def v132842 (c c' : ZMod p) (L L' : w131897 → ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω =>
  (w697364 p n).symm (c • w697364 p n (L ω) + c' • w697364 p n (L' ω))

theorem w852800 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    w117678 p i ((w697364 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((w697364 p n).apply_symm_apply v) ⟨i, hi⟩

theorem w531014 (c c' : ZMod p) (L L' : w131897 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    w117678 p i ∘ v132842 c c' L L' = fun ω => c * w117678 p i (L ω) + c' * w117678 p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, v132842, w852800 _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem w500738 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : w131897 → ZMod (p ^ n)}
    (h : w369767 (v908891 L L')) : w369767 (v908891 (v132842 c c' L L') L') := by
  refine w879404 (f := fun x => ((w697364 p n).symm (c • w697364 p n x.1 + c' • w697364 p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((w697364 p n).injective (smul_right_injective _ hc
    (add_right_cancel ((w697364 p n).symm.injective e)))) rfl

theorem w160262 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : w131897 → Γ} {e' : w131897 → Δ}
    (h : w369767 (v908891 e e')) : w369767 (v908891 e' e) :=
  let ⟨u, u', ind⟩ := w250976.1 h
  w250976.2 ⟨u', u, ind.symm⟩

theorem w143573 {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) {i : ℕ} (hi : i < n) :
    w369767 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := w250976.1 h
  w250976.2 ⟨u.comp (w898873 hi), u'.comp (w898873 hi),
    ind.mono (w733382 _ _) (w733382 _ _)⟩

theorem w037973 {Γ : Type} [Fintype Γ] {e e' : w131897 → Γ} (h : w369767 (v908891 e e')) :
    w369767 fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ v908891 e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ w879404 h (Equiv.bijective _)

variable [W.IsDense] (D : v873289 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : w131897 → ZMod (p ^ n)}

private theorem w063828 (D : v873289 W) {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    ∃ K : Set W.M.F, w062227 K ∧ (∀ γ, w485894 p γ → ∀ i < n,
      D.w173384 γ (w117678 p i ∘ L) ∈ K ∧ D.w173384 γ (w117678 p i ∘ L') ∈ K) ∧ ∀ x ∈ K, w521195 x := by
  obtain ⟨K, flat, mem, w252960, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => w117678 p i (L ω)) (fun i : Fin n => w117678 p i (L' ω)) α) (w879404 h
      (((w697364 p n).prodCongr (w697364 p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (w252960 x hx).1⟩

theorem w903928 {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.w173384 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.w173384 γ' e' = D.w173384 γ e ⊞₂ D.w173384 γ' e' := by
  obtain ⟨u, u', -⟩ := w250976.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.w173384 γ' e') (D.v791575 hγ u hc)
  have := D.le hγ hγ' h _ _ (w879404 (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.v791575 hγ' u' hc', D.v791575 hγ u hc] at this

theorem w462269 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (h : w369767 (v908891 L L')) : w901719 D n γ L ⊞₂ w901719 D n γ' L' = w381257 (Finset.range n)
      fun i => D.w173384 (γ i) (w117678 p i ∘ L) ⊞₂ D.w173384 (γ' i) (w117678 p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := w063828 D h
  exact w761187 flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem w561969 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : w369767 (v908891 L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    w901719 D n γ (v132842 c c' L L') ⊞₂ w901719 D n γ' L' = w901719 D n γ L ⊞₂ w901719 D n γ' L' := by
  rw [w462269 D hγ hγ' (w500738 hc c' h), w462269 D hγ hγ' h]
  refine w660159 fun i hi => ?_
  rw [w531014 c c' L L' (Finset.mem_range.1 hi)]
  exact w903928 D (hγ i) (hγ' i) (hle i) (w143573 h (Finset.mem_range.1 hi)) hc c'

theorem w057658 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : w369767 L) :
    w901719 D n γ L = w901719 D n γ' L :=
  w660159 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (w898873 (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.w550038.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem w245494 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : w369767 L) :
    w901719 D n (fun i => if i = m then a else 0) L = D.w173384 a (w117678 p m ∘ L) := by
  unfold w901719
  rw [w191323 (Finset.mem_range.2 hm) fun i hi w713276 => ?_]
  · exact congrArg (D.w173384 · _) (by simp)
  · simpa only [w713276, ↓reduceIte] using D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))

theorem w217297 (hL : w369767 L) : w901719 D n 0 L = 0 :=
  w131576 fun i hi => D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))

theorem w225049 (θ : ℝ≥0) (hL : w369767 L) : w901719 D n (fun _ _ => θ) L = θ • w851296 W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (w625531 (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, w918709 hL]

theorem w543219 (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i)) (hδ : ∀ i, w485894 p (δ i))
    (w472162 : ∀ i, w485894 p (δ' i)) (h : w369767 (v908891 L L')) :
    w901719 D n (γ + δ) L ⊞₂ w901719 D n (γ' + δ') L' =
      (w901719 D n γ L ⊞₂ w901719 D n γ' L') ⊞₂ (w901719 D n δ L ⊞₂ w901719 D n δ' L') ∧
    w530770 (w901719 D n γ L ⊞₂ w901719 D n γ' L') (w901719 D n δ L ⊞₂ w901719 D n δ' L') =
      w530770 (w901719 D n γ L) (w901719 D n δ L) + w530770 (w901719 D n γ' L') (w901719 D n δ' L') := by
  obtain ⟨u, u', ind⟩ := w250976.1 h
  obtain ⟨K, flat, mem, -⟩ := w063828 D h
  have cone : w848504 K := ⟨flat.zero, flat.smul, flat.box⟩
  have w516973 : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → w901719 D n γ L ∈ K ∧ w901719 D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.w381257 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.w381257 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (w516973 γ hγ).1
  have hb := (w516973 δ hδ).1
  have hc := (w516973 γ' hγ').2
  have hd := (w516973 δ' w472162).2
  rw [(w625531 hγ hδ 1 u).1, (w625531 hγ' w472162 1 u').1]
  refine ⟨w062227.w573246 flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), w044525 _ (w901719 D n δ L),
    w044525 _ (w901719 D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    w145035 ind ((w309439 hδ).w252960 _ u) ((w309439 hδ).eqv.v062926 u) ((w309439 hγ').eqv.v062926 u'),
    w145035 ind.symm ((w309439 w472162).w252960 _ u') ((w309439 w472162).eqv.v062926 u')
      ((w309439 hγ).eqv.v062926 u), w044525 (w901719 D n δ L), w044525 (w901719 D n δ' L')]
  ring

def w750049 (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0) (e : w131897 → Fin n → ZMod p) : W.M.F :=
  w901719 D n γ ((w697364 p n).symm ∘ e)

theorem w438213 (hγ : ∀ i, w485894 p (γ i)) : w762319 (w750049 (n := n) D γ) :=
  ⟨(w309439 (D := D) hγ).eqv.comp (w546029 (w697364 p n).symm),
    fun E hE => (w309439 (D := D) hγ).w252960 _ (hE.comp (w546029 (w697364 p n).symm))⟩

theorem w419344 (hγ : ∀ i, w485894 p (γ i)) (θ : ℝ≥0) :
    w345695 θ (w750049 (n := n) D (γ ⊓ fun _ _ => θ)) (w750049 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, w485894 p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, w485894 p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (w485894.const θ).v121055 (hγ i).1
  have w001209 : ∀ e : w131897 → Fin n → ZMod p, w851296 W e = w851296 W ((w697364 p n).symm ∘ e) := fun e =>
    w715882 (fun a b h => (w697364 p n).symm.injective h) (w733382 _ _)
  have w198004 : ∀ {e : w131897 → Fin n → ZMod p}, w369767 e → w369767 ((w697364 p n).symm ∘ e) := fun he =>
    w879404 he (w697364 p n).symm.bijective
  refine ⟨w438213 D hM, w438213 D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [w750049, w750049, ← (w625531 hP hM 1 (w198004 he)).1, w001209, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], w225049 D θ (w198004 he)]
  · have hL : w369767 (v908891 ((w697364 p n).symm ∘ E) ((w697364 p n).symm ∘ E')) :=
      hE.comp (w546029 ((w697364 p n).symm.prodCongr (w697364 p n).symm))
    simp only [w750049]
    rw [show (w697364 p n).symm ∘ (fun ω => E ω + E' ω) =
        v132842 1 1 ((w697364 p n).symm ∘ E) ((w697364 p n).symm ∘ E') from funext fun ω => by simp [v132842],
      w001209, ← w225049 D θ (w250976.1 hL).2.1]
    exact w561969 D hM (fun _ => w485894.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine w660159 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show w117678 p i ∘ (w697364 p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (w117678 p i ∘ (w697364 p n).symm ∘ e) ω from funext fun ω => by
        simp [w852800 _ hi]]
    exact D.v791575 (hM i) ((w198004 he).comp (w898873 hi)) (neg_ne_zero.2 one_ne_zero)

end w357961.w534253.w357961.w080701.w352282
