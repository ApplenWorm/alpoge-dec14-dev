module

public import P.M37220
import P.M36795

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.v362312
open _root_.w357961
open w903466 w080701 w894829
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def v224196 (x : (w131897 → Γ) → W.M.F) (y : (w131897 → Δ) → W.M.F) (E : w131897 → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem w782082 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : w131897 → Γ} {B : w131897 → Δ}
    {A' : w131897 → Γ'} {B' : w131897 → Δ'} (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    w369767 (v908891 (v908891 A A') (v908891 B B')) :=
  h.comp (w546029 (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (w131897 → Γ) → W.M.F} {y y' : (w131897 → Δ) → W.M.F}
theorem w455288 (hx : Eqv x) (hy : Eqv y) : Eqv (v224196 x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := w250976.1 hE
  rw [v224196, w497732, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem v414092 {xs : ℕ → (w131897 → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, w369767 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := w250976.1 hE
  have t := fun (D : w131897 → Γ) (hD : w369767 D) =>
    (w327532.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem w253540 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem w073360 {x'' : (w131897 → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, w369767 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (w250976.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem w250391 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (w546029 (e.toEquiv.prodCongr e.toEquiv)))

theorem w198076 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using w250391 e.symm h

end Limits

variable [W.IsDense]
theorem w797064 (hx : w762319 x) (hy : w762319 y) {A : w131897 → Γ} {B : w131897 → Δ} (u : w369767 (v908891 A B)) :
    w521195 (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := w250976.1 u
  (w025576 i (hx.w252960 A a) (hx.eqv.v062926 a) (hy.eqv.v062926 b)).2 (hy.w252960 B b)

theorem w285264 (hx : w762319 x) (hy : w762319 y) : w762319 (v224196 x y) :=
  ⟨w455288 hx.eqv hy.eqv, fun _ hE => w797064 hx hy hE⟩

theorem w191528 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : w131897 → Γ}
    {B B' : w131897 → Δ} (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := w250976.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (w250976.1 u) (w250976.1 u')
  exact (w986775 i (hx.w252960 A a) (hy.w252960 B b) (w797064 hx hy u)
    ((hx.eqv.v062926 a).mono (w918754 _ _)) ((hy.eqv.v062926 b).mono (w240671 _ _))
    ((hx'.v062926 a').mono (w918754 _ _)) ((hy'.v062926 b').mono (w240671 _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem w117118 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (v224196 x y) (v224196 x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := w250976.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := w250976.1 (w782082 hE)
  simp only [v224196, Prod.fst_add, Prod.snd_add]
  rw [w191528 hx hy hx' hy' (w250976.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    w191528 hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem w229607 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : w762319 y') {A A' : w131897 → Γ}
    {B B' : w131897 → Δ} (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    w831599 (v908891 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := w250976.1 (w782082 h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (w250976.1 u) (w250976.1 u')
  have w427552 := (w140289 (v908891 A A')).1.box _
    ((hx.eqv.v062926 a).mono (w918754 _ _)) _ ((hx'.v062926 a').mono (w240671 _ _))
  have w953869 := (w140289 (v908891 B B')).1.box _
    ((hy.eqv.v062926 b).mono (w918754 _ _)) _ ((hy'.eqv.v062926 b').mono (w240671 _ _))
  rw [w191528 hx hy hx' hy'.eqv h, w661912, w106827 i.symm (fun _ _ e => e)
    (w797064 hy hy' u') w953869 w427552, w831599]
  exact v767560.w999090 ((w140289 _).1.w014900 (w140289 _).2) w427552

omit [Fintype Γ] [W.IsDense] in
theorem w232667 (A A' : w131897 → Γ) (u : W.M.F) :
    w831599 (v908891 (fun ω => A ω + A' ω) A') u = w831599 (v908891 A A') u :=
  w542026 (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem w900100 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : w762319 y')
    (h : Le (v224196 x y) (v224196 x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := w264918 (Δ × Δ) hA.1
  have u : w369767 (v908891 (v908891 A fun ω => (F ω).1) (v908891 A' fun ω => (F ω).2)) :=
    w782082 (w250976.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := w250976.1 u
  have s := shift v j fun c => c
  have e := congrArg (w831599 (v908891 (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [v224196, Prod.fst_add, Prod.snd_add] at e
  rwa [w229607 hx hy hx' hy' (w250976.2 ⟨s.1, w, s.2⟩), w232667,
    w229607 hx hy hx' hy' u] at e

end w357961.w534253.w357961.w560388.v362312
