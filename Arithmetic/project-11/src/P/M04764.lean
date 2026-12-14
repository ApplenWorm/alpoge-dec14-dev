module

public import P.M69044
import P.M36795

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w560388.v362312
open w903466 w080701 w894829
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def v224196 (x : (w131897 → Γ) → W.M.F) (y : (w131897 → Δ) → W.M.F) (E : w131897 → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem w782082 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : w131897 → Γ} {B : w131897 → Δ} {A' : w131897 → Γ'} {B' : w131897 → Δ'}
    (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    w369767 (v908891 (v908891 A A') (v908891 B B')) := h.comp (w546029 (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (w131897 → Γ) → W.M.F} {y y' : (w131897 → Δ) → W.M.F}
theorem w455288 (hx : Eqv x) (hy : Eqv y) : Eqv (v224196 x y) := fun g E hE => by
  have u : w369767 (v908891 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [v224196, w497732, hx g _ u.v206528, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem v414092 {xs : ℕ → (w131897 → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, w369767 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, w369767 L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (w327532.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.w153800 id).v206528) ((box E hE.v206528).congr fun n => (h n E E' hE).symm)
theorem w253540 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem w073360 {x'' : (w131897 → Γ) → W.M.F} (h : Le x x') (e : ∀ E, w369767 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem w250391 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (w546029 (e.toEquiv.prodCongr e.toEquiv)))
theorem w198076 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using w250391 e.symm h
end Limits

variable [W.IsDense]
theorem w797064 (hx : w762319 x) (hy : w762319 y) {A : w131897 → Γ} {B : w131897 → Δ} (u : w369767 (v908891 A B)) : w521195 (x A ⊞₂ y B) :=
  (w025576 u.v255836 (hx.w252960 _ u.v206528) (hx.eqv.v062926 u.v206528) (hy.eqv.v062926 u.snd)).2 (hy.w252960 _ u.snd)
theorem w285264 (hx : w762319 x) (hy : w762319 y) : w762319 (v224196 x y) :=
  ⟨w455288 hx.eqv hy.eqv, fun E hE => w797064 hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem w191528 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : w131897 → Γ} {B B' : w131897 → Δ}
    (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := w250976.1 h
  exact (w986775 ind (hx.w252960 _ u.v206528) (hy.w252960 _ u.snd) (w797064 hx hy u)
    ((hx.eqv.v062926 u.v206528).mono (w918754 A B)) ((hy.eqv.v062926 u.snd).mono (w240671 A B))
    ((hx'.v062926 u'.v206528).mono (w918754 A' B')) ((hy'.v062926 u'.snd).mono (w240671 A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem w117118 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (v224196 x y) (v224196 x' y') := fun E E' hE => by
  have cross := w782082 (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (w191528 hx hy hx' hy' (hE.w153800 id)).trans (.trans ?_ (w191528 hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.v206528) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem w229607 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : w762319 y') {A A' : w131897 → Γ} {B B' : w131897 → Δ}
    (h : w369767 (v908891 (v908891 A B) (v908891 A' B'))) :
    w831599 (v908891 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := w782082 h
  have fix : v050344 (v908891 A A') (x A ⊞₂ x' A') := (w455288 hx.eqv hx').v062926 cross.v206528
  have fix' : v050344 (v908891 B B') (y B ⊞₂ y' B') := (w455288 hy.eqv hy'.eqv).v062926 cross.snd
  rw [w191528 hx hy hx' hy'.eqv h, w661912,
    w106827 cross.v255836.symm (w656511 _) (w797064 hy hy' cross.snd) fix' fix]
  exact v767560.w999090 ((w140289 _).1.w014900 (w140289 _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem w232667 (A A' : w131897 → Γ) (u : W.M.F) : w831599 (v908891 (fun ω => A ω + A' ω) A') u = w831599 (v908891 A A') u :=
  w542026 (w733382 (fun c : Γ × Γ => (c.1 + c.2, c.2)) (v908891 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem w900100 (hx : w762319 x) (hy : w762319 y) (hx' : Eqv x') (hy' : w762319 y') (h : Le (v224196 x y) (v224196 x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := w264918 (Δ × Δ) hA.1
  have all : w369767 (v908891 (v908891 A fun ω => (B ω).1) (v908891 A' fun ω => (B ω).2)) :=
    w782082 (w250976.2 ⟨hA, (hB :), ind.symm⟩ : w369767 (v908891 (v908891 A A') B))
  have w043798 : w369767 (v908891 (v908891 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (v908891 A' fun ω => (B ω).2)) :=
    all.w153800 id
  rw [← w229607 hx hy hx' hy' all, ← w229607 hx hy hx' hy' w043798, w232667]
  have fixed := h _ _ all
  exact congrArg (w831599 (v908891 A A')) fixed

end w357961.w560388.v362312
