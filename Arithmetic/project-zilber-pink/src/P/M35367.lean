module

public import P.M22460

public import P.M22305

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w147101)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (w590214)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.w521195
export _root_.w357961.w080701.w521195 (w520991)
end w357961.w534253.w357961.w080701.w521195
namespace w357961.w534253.w357961.w080701.Loc
export _root_.w357961.w080701.Loc (v361912)
end w357961.w534253.w357961.w080701.Loc
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w503276)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w121177 w831518 w794165 w693125 w717349 w038301)
export _root_.w357961.w080701 (w548543 w024786 w299084)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

section Products

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {x y V : σ → W.M.F}

theorem w699895 (h : w380137 Z) (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α))
    (hV : ∀ α, w521195 (V α) ∧ v050344 (Z α) (V α)) (hs : ∀ α, w521195 (x α ⊞₂ V α)) (t : ℝ≥0) :
    w381257 Finset.univ x ⊞₂ t • w381257 Finset.univ V = w381257 Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), w610132 q → w530770 (x α) q = 0 ∧ w530770 (V α) q = 0 := fun α q hq =>
    ⟨w521195.w520991 (hx α).1 (v050344.w590214 (hx α).2 (h.1 α)) hq,
      w521195.w520991 (hV α).1 (v050344.w590214 (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : w131897 => ()) := by
    refine ⟨Loc.v361912 h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [w063112.w147101 (fun _ => trivial : ∀ _ : w131897, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, w521195 y ∧ v050344 (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨w038301 (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (w140289 _).1.box _ ((w140289 _).1.smul a _ (hx α).2) _ ((w140289 _).1.smul b _ (hV α).2)⟩
  rw [w024786]
  exact (w890687 h hind (fun α => let hf := w717349 (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, w903466.zero_smul', w360789]⟩)
    (fun α => ⟨0, t, by rw [w903466.zero_smul', w305512]⟩) (w140289 _).1.zero
    (w140289 _).1.zero).2.2.2

theorem w957559 (h : w380137 Z) (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α))
    (hy : ∀ α, w521195 (y α) ∧ v050344 (Z α) (y α)) (hV : ∀ α, w521195 (V α) ∧ v050344 (Z α) (V α))
    (w986635 : ∀ α, w521195 (x α ⊞₂ V α)) (w419095 : ∀ α, w521195 (y α ⊞₂ V α)) (w305471 : ∀ α, w623087 (V α) (x α) (y α)) :
    w623087 (w381257 Finset.univ V) (w381257 Finset.univ x) (w381257 Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => w305471 α]
    exact tendsto_finsetSum Finset.univ fun α _ => w299084 (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (w299084 _ _ _) hsum fun t => ?_)
    (w794165 _ _ _)
  rw [w699895 h hx hV w986635 t, w699895 h hy hV w419095 t]
  exact w121177 _ _ _

theorem w980544 {Δ Θ : Type} {Y : w131897 → Δ} {Y' : w131897 → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : w521195 V) (hV : v050344 Y V) (w943557 : v050344 Y' Ξ) (hx : v050344 Y' x) (hy : v050344 Y' y) :
    w831518 (V ⊞₂ Ξ) x y = w831518 Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : v050344 Y' a) (hb : v050344 Y' b) =>
    w408906 h (hN.smul t) ((w140289 Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, v050344 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [w658576, w661912 z, ← (hc t ((w140289 Y').1.smul t _ w943557) hz).2, w661912 (t • Ξ)]
  unfold w831518
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((w140289 Y').1.box _ hx _ ((w140289 Y').1.smul t _ w943557))
    ((w140289 Y').1.box _ hy _ ((w140289 Y').1.smul t _ w943557))).1

end Products

private theorem w812114 {K : Type} [Field K] {M : w322504 K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : w062227 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((w381257 Finset.univ fun α => w381257 s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • w381257 s F)) =
      w381257 Finset.univ fun α => w381257 s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.w298875 hF)
  simp only [h.w761187 (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← w024786]
  rw [h.w761187 (fun α _ => h.w298875 (ha α)) fun _ _ => hS, w975095, Finset.card_univ,
    mul_smul]

private theorem w176140 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → w131897 → ZMod (p ^ (n + 1))}
    (hE : w369767 fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {ϱ : ℝ≥0} (w041845 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : w369767 (w020511 i a E)) :
    D.w173384 γ (w117678 p i ∘ v957874 a E) ⊞₂ ϱ • w851296 W (w035907 i E) =
      D.w173384 γ (w020511 i a E) ⊞₂ ϱ • w851296 W (w035907 i E) := by
  obtain ⟨κ, hκ⟩ := w693125 hi a
  have e : w117678 p i ∘ v957874 a E = fun ω => w020511 i a E ω + κ (w035907 i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (w020511 i a E) (w035907 i E) :=
    w133732 (w775807 hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (w459080 hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact w548543 (D.eqv γ hγ) (v873289.w963061 D hγ w041845) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem w027643 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w521195 (w532075 W n E) ∧ v050344 E (w532075 W n E) := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := w369767.w503276 hE (w188743 (Z' := fun _ : w131897 => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (w802348 (D := D) hE hB).2.1

theorem w936189 {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : v050344 (fun ω β => E (i β) ω) x)
    (hy : v050344 (fun ω β => E (i β) ω) y) :
    w831518 (w075987 W n E) x y = w831518 (w075987 W n (E ∘ i)) x y := by
  classical
  have hu := (w834876.1 hE).1
  obtain ⟨𝒦, w209780, hm, hN⟩ := w525773 (W := W) (w834876.1 hE).2 fun α => w027643 (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := w381257 s fun α => w532075 W n (E α)
  have hV : V ∈ 𝒦 := w209780.w298875 fun α _ => hm α
  have w943557 : w075987 W n (E ∘ i) ∈ 𝒦 := w209780.w298875 fun β _ => hm (i β)
  have hsplit : w075987 W n E = V ⊞₂ w075987 W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [w075987, w075987, hu, w209780.w300962 (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, w209780.w200271 i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, w980544 (Y := Y) (w133732 hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (w140289 _).1.w381257 fun α hα =>
      v050344.mono (w027643 (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (w140289 _).1.w381257 fun β _ => v050344.mono (w027643 (hu (i β))).2 fun _ _ e => congrFun e β

theorem w926577 {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, w485894 p (γ α i)) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (v957874 (g α) E))
      (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (w111980 (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have w041845 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → w131897 → ZMod (p ^ (n + 1)), w933111 E L →
      ((w381257 Finset.univ fun α => w381257 (Finset.range (n + 1)) fun i =>
          D.w173384 (γ α i) (w117678 p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • w381257 (Finset.range (n + 1)) fun i => w851296 W (w035907 i E))) =
      w381257 Finset.univ fun α => w381257 (Finset.range (n + 1)) fun i =>
        D.w173384 (γ α i) (w117678 p i ∘ L α) ⊞₂ ϱ • w851296 W (w035907 i E) := fun L hL => by
    obtain ⟨𝒦, w209780⟩ := w904035 D (w933111.w405995 hL hE)
    exact w812114 w209780.flat _ (F := fun i => w851296 W (w035907 i E))
      (fun α i hi => w209780.w173384 (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.w606721 (Finset.mem_range.1 hi).le]; exact w209780.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := w775807 (w933111.w405995 (w259813 E hg) hE)
  refine w922032 (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [w637279 hE]
  refine (mk _ (w210828 E hg)).trans ((w660159 fun α _ => w660159 fun i hi => ?_).trans
    (mk _ (w259813 E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : w369767 (w020511 i (g α) E) := by
    rw [← w302150 (g α) E hi']; exact (w834876.1 hu').1 (α, ⟨i, hi'⟩)
  rw [w302150 (g α) E hi']
  exact w176140 hE (g α) hi' (hγ α i) (w041845 α i hi) hu

theorem w796551 {E : σ → w131897 → ZMod (p ^ (n + 1))} (hE : w369767 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, w485894 p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, v050344 (v957874 (g α) E) (x α))
    (h : ∀ α, w623087 (w532075 W (n + 1) (v957874 (g α) E)) (x α) (w901719 D (n + 1) (γ α) (v957874 (g α) E)))
    (hp : 3 ≤ p) :
    w623087 (w075987 W (n + 1) E) (w381257 Finset.univ x)
      (w381257 Finset.univ fun α => w901719 D (n + 1) (γ α) (w111980 (g α) E)) := by
  have hL : w369767 fun ω α => v957874 (g α) E ω := w933111.w405995 (w210828 E hg) hE
  have w770479 := (w834876.1 hL).1
  have w430034 := fun α => w623087.w117678 (w770479 α) hp (hγ α) (h α)
  have w547274 := fun α => w623087.w117678 (D := D) (w770479 α) hp (hγ α) (w922032 (t := 0) rfl)
  have hy : ∀ α, w521195 (w901719 D (n + 1) (γ α) (v957874 (g α) E)) ∧
      v050344 (v957874 (g α) E) (w901719 D (n + 1) (γ α) (v957874 (g α) E)) := fun α => by
    obtain ⟨𝒦, w209780⟩ := w904035 D (E := fun (_ : Unit) => v957874 (g α) E)
      (w063112.w523873 (w770479 α) (Equiv.funUnique Unit _).symm)
    have hm := w228368.w901719 w209780 (hγ α) ()
    exact ⟨w209780.w252960 _ hm, v050344.mono (w209780.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := w957559 (Z := fun α => v957874 (g α) E) (x := x)
    (y := fun α => w901719 D (n + 1) (γ α) (v957874 (g α) E))
    (V := fun α => w532075 W (n + 1) (v957874 (g α) E)) (w834876.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', w360789] using (w430034 α).1 0, hx α⟩) hy
    (fun α => w027643 (w770479 α)) (fun α => by simpa only [one_smul] using (w430034 α).1 1)
    (fun α => by simpa only [one_smul] using (w547274 α).1 1) h
  rw [show (w381257 Finset.univ fun α => w532075 W (n + 1) (v957874 (g α) E)) = w075987 W (n + 1) E from
    w933111.w267720 (w210828 E hg) hE] at hA
  exact hA.trans (w926577 hE hg hγ)

end w357961.w534253.w357961.w080701
