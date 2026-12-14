module

public import P.M99724
public import P.M22305

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Products
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, w131897 → Γ α} {x y V : σ → W.M.F}
theorem w699895 (h : w380137 Z) (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) (hV : ∀ α, w521195 (V α) ∧ v050344 (Z α) (V α))
    (hs : ∀ α, w521195 (x α ⊞₂ V α)) (t : ℝ≥0) :
    w381257 Finset.univ x ⊞₂ t • w381257 Finset.univ V = w381257 Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := w264918 Unit (Loc.v361912 h.1)
  rw [w024786]
  refine (w890687 h ind.symm (fun α => (w717349 (x α) (V α)).w734597) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (w140289 Z').1.zero (w140289 Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨w038301 (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.w520991 ((hx α).2.w590214 (h.1 α)) hu,
      (hV α).1.w520991 ((hV α).2.w590214 (h.1 α)) hu⟩) a b,
    (w140289 _).1.box _ ((w140289 _).1.smul a _ (hx α).2) _ ((w140289 _).1.smul b _ (hV α).2)⟩

theorem w957559 (h : w380137 Z) (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) (hy : ∀ α, w521195 (y α) ∧ v050344 (Z α) (y α))
    (hV : ∀ α, w521195 (V α) ∧ v050344 (Z α) (V α)) (w986635 : ∀ α, w521195 (x α ⊞₂ V α)) (w419095 : ∀ α, w521195 (y α ⊞₂ V α))
    (w305471 : ∀ α, w623087 (V α) (x α) (y α)) : w623087 (w381257 Finset.univ V) (w381257 Finset.univ x) (w381257 Finset.univ y) := by
  refine w012130.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => w012130.1 (w305471 α)))
  rw [w699895 h hx hV w986635, w699895 h hy hV w419095]
  exact w121177 _ _ _

theorem w980544 {Δ Θ : Type} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : w521195 V)
    (hV : v050344 Y V) (w943557 : v050344 Y' Ξ) (hx : v050344 Y' x) (hy : v050344 Y' y) : w831518 (V ⊞₂ Ξ) x y = w831518 Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (w140289 Y).1.smul t _ hV
  have w943557 := (w140289 Y').1.smul t _ w943557
  have split : ∀ z : W.M.F, v050344 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [w658576, w661912 z, w661912 z, (w408906 h hN hV w943557 hz).2]
  rw [split x hx, split y hy, (w408906 h hN hV ((w140289 Y').1.box _ hx _ w943557) ((w140289 Y').1.box _ hy _ w943557)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem w027643 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w521195 (w532075 W n E) ∧ v050344 E (w532075 W n E) := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨D⟩ := w480219 (W := W)
  exact (w802348 (D := D) hE hB).2.1

theorem w936189 {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : v050344 (fun ω β => E (i β) ω) x) (hy : v050344 (fun ω β => E (i β) ω) y) :
    w831518 (w075987 W n E) x y = w831518 (w075987 W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, h⟩ := w904035 D hE
  have w596062 := fun α => w027643 (W := W) ((w834876.1 hE).1 α)
  have split : w075987 W n E = (w381257 (Finset.univ.map i)ᶜ fun α => w532075 W n (E α)) ⊞₂ w075987 W n (E ∘ i) := by
    rw [w075987, w075987, ← Finset.union_compl (Finset.univ.map i), h.flat.w300962 disjoint_compl_right fun α _ => h.w596062 α,
      h.flat.w200271 i fun β _ => h.w596062 _, w661912]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    w133732 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact w980544 ind (h.w252960 _ (h.flat.w298875 fun α _ => h.w596062 α))
    ((w140289 _).1.w381257 fun α hα => (w596062 α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((w140289 _).1.w381257 fun β _ => (w596062 (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem w154686 {E L : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) (hL : w933111 E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, w485894 p (γ α i)) (t : ℝ≥0) :
    (w381257 Finset.univ fun α => w901719 D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • w075987 W n E =
      w381257 Finset.univ fun α => w381257 (Finset.range n) fun i =>
        D.w173384 (γ α i) (w117678 p i ∘ L α) ⊞₂ t • w851296 W (w035907 i E) := by
  obtain ⟨𝒦, h⟩ := w904035 D (hL.w405995 hE)
  have low : ∀ i ∈ Finset.range n, t • w851296 W (w035907 i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.w606721 (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← w975095, w637279 hE, w024786,
    ← h.flat.w761187 (fun α _ => h.w901719 (hγ α) α) fun _ _ => h.flat.w298875 low]
  exact w660159 fun α _ => (h.flat.w761187 (fun i hi => h.w173384 (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem w926577 {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, w485894 p (γ α i)) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (v957874 (g α) E))
      (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (w111980 (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have w118672 := w259813 E hg
  refine w922032 (t := Fintype.card σ * t) ?_
  rw [w154686 hE (w210828 E hg) hγ, w154686 hE w118672 hγ]
  refine w660159 fun α _ => w660159 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := w693125 hi (g α)
  have ind : Indep (w117678 p i ∘ w111980 (g α) E) (w035907 i E) := (w481628 (w118672.w405995 hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((w118672 i hi.le ω ω').2 (congrFun e))
  rw [← w548543 (D.eqv _ (hγ α i)) (D.w963061 (hγ α i) (ht α i hi))
    ((w834876.1 (w775807 (w118672.w405995 hE))).1 (α, ⟨i, hi⟩)) ind κ, w302150 _ _ hi]
  exact congrArg (fun e => D.w173384 (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem w796551 {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, w485894 p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, v050344 (v957874 (g α) E) (x α))
    (h : ∀ α, w623087 (w532075 W (n + 1) (v957874 (g α) E)) (x α) (w901719 D (n + 1) (γ α) (v957874 (g α) E))) (hp : 3 ≤ p) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ x)
      (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (w111980 (g α) E)) := by
  obtain ⟨w405995, ind⟩ := w834876.1 ((w210828 E hg).w405995 hE)
  have w733626 := fun α => ((h α).w117678 (w405995 α) hp (hγ α)).1
  have ny := fun α => ((w623087.v419109 _ (w901719 D (n + 1) (γ α) (v957874 (g α) E))).w117678 (w405995 α) hp (hγ α)).1
  have := w957559 ind (fun α => ⟨by simpa using w733626 α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (w309439 (hγ α)).eqv.v062926 (w405995 α)⟩) (fun α => w027643 (w405995 α))
    (fun α => by simpa using w733626 α 1) (fun α => by simpa using ny α 1) h
  refine w623087.trans ?_ (w926577 hE hg hγ)
  rwa [← (w210828 E hg).w267720 hE]

end w357961.w080701
