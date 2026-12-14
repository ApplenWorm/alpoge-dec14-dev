module

public import P.M11052

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560

section Seq
variable {Γ : Type} [Fintype Γ]
def w095390 (E : ℕ → w131897 → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), w369767 fun ω α => E (i α) ω
variable {E : ℕ → w131897 → Γ} (hE : w095390 E)
include hE
theorem w095390.v908891 {a b : ℕ} (h : a ≠ b) : w369767 (v908891 (E a) (E b)) :=
  w523873 (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem w095390.v654149 : ∃ g, w353212 (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    w855205 (hE.v908891 (a := 0) (b := 1) (by simp)) (hE.v908891 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (w426155 (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section w400208
variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem w095390.w460872 {E : ℕ → w131897 → Γ} (hE : w095390 E) {z : (w131897 → Γ) → (w131897 → Γ) → W.M.F}
    (hz : ∀ (g : w328301) L L', w369767 (w080701.v908891 L L') → g • z L L' = z (w205776 g L) (w205776 g L')) :
    Tendsto (w199037 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (w831599 (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.v654149
  have w254759 := hE.v908891 (a := 0) (b := 1) (by simp)
  have fix : v050344 (w080701.v908891 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ w254759, show w205776 g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show w205776 g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (w616886 hg fix).2
  simp only [hz _ _ _ w254759, hg.keep] at this
  exact this.congr fun N => w632751 fun i _ => congrArg _ (hg.move i)
def w131330 (c : ℝ≥0) (y : (w131897 → Γ) → W.M.F) (L L' : w131897 → Γ) : W.M.F := y L' ⊞₂ c • w851296 W fun ω => L ω + L' ω
theorem w783331 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : w328301) (L L' : w131897 → Γ) (h : w369767 (v908891 L L')) :
    g • w131330 c y L L' = w131330 c y (w205776 g L) (w205776 g L') := by
  rw [w131330, w497732, smul_comm, hy g _ (w949131 h), w700113 g (w949131 (w082672 h)).1]
  rfl
theorem w095390.w081714 {E : ℕ → w131897 → Γ} (hE : w095390 E) {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (w199037 fun i => w131330 c y (E 0) (E (i + 1))) atTop (𝓝 (v551651 W c y (E 0))) := by
  rw [w295944 hy c (hE.v908891 (a := 0) (b := 1) (by simp))]
  exact hE.w460872 (w783331 hy c)
end w400208

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}
theorem w548252 : w117678 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [w117678]
theorem w906325 : w117678 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [w117678, ZMod.val_one]
def w888111 (D : v873289 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : w131897 → ZMod (p ^ n)) : W.M.F :=
  w729225 D β (w922780 p n ∘ L') ⊞₂ w729225 D (fun _ _ => c) fun ω => w922780 p n (L ω) + w922780 p n (L' ω)

variable [W.IsDense] (D : v873289 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i))
omit [W.IsDense] in
theorem w775807 {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w369767 (v908891 (w922780 p n ∘ L) (w922780 p n ∘ L')) := w523873 h ((w922780 p n).prodCongr (w922780 p n))
omit [W.IsDense] in
theorem w747153 (β : ℕ → ℝ → ℝ≥0) (L : w131897 → ZMod (p ^ n)) : w729225 D β (w922780 p n ∘ L) = w901719 D n β L := by
  rw [w729225, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem w325222 (β : ℕ → ℝ → ℝ≥0) (L L' : w131897 → ZMod (p ^ n)) : w888111 D c β L L' =
    w381257 (Finset.range n) (fun i => D.w173384 (β i) (w117678 p i ∘ L')) ⊞₂
      w381257 (Finset.range n) fun i => D.w173384 (fun _ => c) fun ω => w117678 p i (L ω) + w117678 p i (L' ω) := by
  rw [w888111, w747153]
  exact congrArg _ (w135631 D fun _ => rfl)
include hβ
theorem w268635 (g : w328301) (L L' : w131897 → ZMod (p ^ n)) (h : w369767 (v908891 L L')) :
    g • w888111 D c β L L' = w888111 D c β (w205776 g L) (w205776 g L') := by
  rw [w888111, w497732]
  exact congrArg₂ _ ((w486928 D hβ).eqv g _ (w949131 (w775807 h)))
    ((w486928 D fun _ => w485894.const c).eqv g _ (w949131 (w082672 (w775807 h))))
theorem w582167 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, β i μ ≤ ϱ) {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w831599 L (w888111 D c β L L') = w901719 D n ((fun _ _ => c) ⊓ β) L := by
  rw [← w747153, ← w517400 D hβ (fun _ => w485894.const c) h0 w041845 (w775807 h)]
  exact w542026 (fun _ _ e => (w922780 p n).injective e) (fun _ _ e => congrArg (w922780 p n) e) _

theorem w242761 (hp : 3 ≤ p) {x : w583508 W (n + 1)} (hx : Eqv x)
    (w305471 : ∀ L, w369767 L → w623087 (w532075 W (n + 1) L) (x L) (w901719 D (n + 1) β L)) {L L' : w131897 → ZMod (p ^ (n + 1))}
    (h : w369767 (v908891 L L')) : w623087 (w075987 W (n + 1) ![L, L']) (w131330 c x L L') (w888111 D c β L L') := by
  have hE : w369767 fun ω α => ![L, L'] α ω := by
    convert w523873 h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := w949131 (w082672 h)
  have e₀ : v957874 (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [v957874]
  have e₁ : v957874 (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [v957874]
  have := w667821 (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => w485894.const c⟩) ![x L', c • w851296 W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.v062926 (w949131 h), e₁.symm ▸ (w140289 _).1.smul c _ (w866599 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ w305471 L' (w949131 h), e₁.symm ▸ w922032 (t := 0) ?_⟩) hp
  · rw [w540025, w540025] at this
    have d₀ : ∀ i, w020511 i (!![0, 1; 1, 1] 0) ![L, L'] = w117678 p i ∘ L' := fun i => by
      funext ω
      simp [w020511, v957874, w548252, w906325]
    have d₁ : ∀ i, w020511 i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => w117678 p i (L ω) + w117678 p i (L' ω) := fun i => by
      funext ω
      simp [w020511, v957874, w906325]
    simp only [d₀, d₁] at this
    rw [w325222]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • w851296 W _) ⊞₂ _ = w901719 D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (w625531 (γ := fun _ => 1) (fun _ => w485894.const 1) hβ c hS).2.1, w918709 hS]

omit [W.IsDense] in
theorem w364542 {Ξ w264715 : W.M.F} (w224517 : w560912.w880964 Ξ w264715) {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L'))
    (w990904 : ∀ i < n, ∀ y, v050344 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) y → w560912.w746031 Ξ w264715 y) :
    w560912.w746031 Ξ w264715 (w888111 D c β L L') := by
  have cone := (w015067 W.mass w224517).cone
  have w405995 : ∀ i < n, w369767 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) := fun i hi => w250976.2
    ⟨(w812984 h).comp (w898873 hi), (w949131 h).comp (w898873 hi),
      (w882778 h).mono (fun _ _ e => congrArg (w117678 p i) e) fun _ _ e => congrArg (w117678 p i) e⟩
  rw [w325222]
  refine cone.box _ (cone.w381257 fun i hi => ?_) _ (cone.w381257 fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact w990904 i hi _ (((D.eqv _ (hβ i)).v062926 (w949131 (w405995 i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact w990904 i hi _ (((D.eqv _ (w485894.const c)).v062926 (w949131 (w082672 (w405995 i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem w565446 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : v050344 (E a) x) (hy : v050344 (E a) y) :
    w831518 (w075987 W n E) x y = w831518 (w532075 W n (E a)) x y := by
  obtain ⟨w405995, ind⟩ := w834876.1 hE
  have basic : ∀ α, w521195 (w532075 W n (E α)) ∧ v050344 (E α) (w532075 W n (E α)) := fun α => by
    obtain ⟨Z, -, w512847⟩ := w264918 Unit (w405995 α).1
    obtain ⟨B, hB, -⟩ := (w405995 α).w503276 w512847.symm
    exact (w802348 (D := D) (w405995 α) hB).2.1
  obtain ⟨𝒦, flat, mem, w252960⟩ := w525773 ind basic
  rw [w075987, ← Finset.insert_erase (Finset.mem_univ a), w665105 flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine w980544 (w426155 hE a).symm (w252960 _ ((w862102 flat).w381257 fun α _ => mem α))
    ((w140289 _).1.w381257 fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem v645221 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, β i μ ≤ ϱ) {x : w583508 W (n + 1)} (hx : Eqv x)
    (w305471 : ∀ L, w369767 L → w623087 (w532075 W (n + 1) L) (x L) (w901719 D (n + 1) β L))
    {E : ℕ → w131897 → ZMod (p ^ (n + 1))} (hE : w095390 E) :
    w225675 (v551651 W c x (E 0)) ^ 2 +
      w831518 (w532075 W (n + 1) (E 0)) (v551651 W c x (E 0)) (w901719 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        w225675 (w901719 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have w254759 := hE.v908891 (a := 0) (b := 1) (by simp)
  have lim := hE.w460872 (w268635 D c hβ)
  rw [w582167 D c hβ h0 w041845 w254759] at lim
  refine w279383 (hE.w081714 hx c) lim fun N => ?_
  have hN : w369767 fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, w512847⟩ := w264918 Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.w503276 w512847.symm
  obtain ⟨w264715, w224517, -, -, -, w990904⟩ := w713188 (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, w264715, w224517, fun i hi => ⟨?_, ?_⟩, (w565446 D hN 0 ((w325495 hx c).v062926 (w812984 w254759))
    ((w309439 fun i => (w485894.const c).min (hβ i).1).eqv.v062926 (w812984 w254759))).ge⟩
  · exact w364542 D c hβ w224517 (hE.v908891 (by simp)) fun m hm y hy => w990904 m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.v908891 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (w131897 → ZMod (p ^ (n + 1))) → (w131897 → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : w328301) L L', w369767 (v908891 L L') → g • z L L' = z (w205776 g L) (w205776 g L')) →
        v050344 (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show w205776 g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show w205776 g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (w827520 (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (w783331 hx c)) (fix _ (w268635 D c hβ))).2 ?_
    convert w242761 D c hβ hp hx w305471 h using 2
    funext b
    fin_cases b <;> rfl

end w357961.w080701.w115140
