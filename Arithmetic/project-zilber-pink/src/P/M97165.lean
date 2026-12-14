module

public import P.M95591

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w353212 w898873 w665105 conj w264918 w015067)
export _root_.w357961.w080701 (w616886 w325495)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w848504
export _root_.w357961.w080701.w848504 (w381257)
end w357961.w534253.w357961.w080701.w848504
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

section Seq

variable {Γ : Type} [Fintype Γ]

def w095390 (E : ℕ → w131897 → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), w369767 fun ω α => E (i α) ω

variable {E : ℕ → w131897 → Γ} (hE : w095390 E)

include hE

theorem w095390.v908891 {a b : ℕ} (h : a ≠ b) : w369767 (v908891 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact w523873 (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem w095390.v654149 : ∃ g, w353212 (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : w328301, w205776 g (E 0) = E 0 ∧ w205776 g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.v908891 one_ne_zero).1 (hE.v908891 i.succ_ne_zero).1 fun c =>
      ((hE.v908891 one_ne_zero).2 c).trans ((hE.v908891 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (w426155 (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section w400208

variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem w095390.w460872 {E : ℕ → w131897 → Γ} (hE : w095390 E) {z : (w131897 → Γ) → (w131897 → Γ) → W.M.F}
    (hz : ∀ (g : w328301) L L', w369767 (w080701.v908891 L L') → g • z L L' = z (w205776 g L) (w205776 g L')) :
    Tendsto (w199037 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (w831599 (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → v050344 (w080701.v908891 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.v908891 hab),
        show w205776 g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show w205776 g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.v654149
  refine ((w616886 hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => w632751 fun i _ => ?_
  rw [hz (g i) _ _ (hE.v908891 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def w131330 (c : ℝ≥0) (y : (w131897 → Γ) → W.M.F) (L L' : w131897 → Γ) : W.M.F :=
  y L' ⊞₂ c • w851296 W fun ω => L ω + L' ω

theorem w783331 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : w328301) (L L' : w131897 → Γ)
    (h : w369767 (v908891 L L')) :
    g • w131330 c y L L' = w131330 c y (w205776 g L) (w205776 g L') := by
  rw [w131330, w131330, w497732, hy g L' (w250976.1 h).2.1, smul_comm,
    w700113 g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem w095390.w081714 {E : ℕ → w131897 → Γ} (hE : w095390 E) {y : (w131897 → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (w199037 fun i => w131330 c y (E 0) (E (i + 1))) atTop (𝓝 (v551651 W c y (E 0))) := by
  convert hE.w460872 (z := w131330 c y) fun g L L' h => w783331 hy c g L L' h using 2
  exact w295944 hy c (hE.v908891 zero_ne_one)

end w400208

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

theorem w548252 : w117678 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [w117678]

theorem w906325 : w117678 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [w117678, ZMod.val_one]

def w888111 (D : v873289 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : w131897 → ZMod (p ^ n)) : W.M.F :=
  w729225 D β (w922780 p n ∘ L') ⊞₂ w729225 D (fun _ _ => c) fun ω => w922780 p n (L ω) + w922780 p n (L' ω)

variable [W.IsDense] (D : v873289 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i))

omit [W.IsDense] in
theorem w775807 {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w369767 (v908891 (w922780 p n ∘ L) (w922780 p n ∘ L')) := by
  exact h.comp (w546029 ((w922780 p n).prodCongr (w922780 p n)))

omit [W.IsDense] in
theorem w747153 (β : ℕ → ℝ → ℝ≥0) (L : w131897 → ZMod (p ^ n)) :
    w729225 D β (w922780 p n ∘ L) = w901719 D n β L := by
  show w901719 D n β ((w922780 p n).symm ∘ w922780 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem w325222 (β : ℕ → ℝ → ℝ≥0) (L L' : w131897 → ZMod (p ^ n)) : w888111 D c β L L' =
    w381257 (Finset.range n) (fun i => D.w173384 (β i) (w117678 p i ∘ L')) ⊞₂
      w381257 (Finset.range n) fun i =>
        D.w173384 (fun _ => c) fun ω => w117678 p i (L ω) + w117678 p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), w922780 p n x i = w117678 p i x := fun x i => by
    simpa using (w852800 i.2 (w922780 p n x)).symm
  rw [w888111, w135631 D (E := w922780 p n ∘ L') (u := fun i => D.w173384 (β i) (w117678 p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    w135631 D (u := fun i => D.w173384 (fun _ => c) fun ω => w117678 p i (L ω) + w117678 p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem w268635 (g : w328301) (L L' : w131897 → ZMod (p ^ n)) (h : w369767 (v908891 L L')) :
    g • w888111 D c β L L' = w888111 D c β (w205776 g L) (w205776 g L') := by
  have u := w775807 h
  rw [w888111, w888111, w497732]
  congr 1
  · exact (w486928 D hβ).eqv g _ (w949131 u)
  · exact (w486928 D fun _ => w485894.const c).eqv g _ (w949131 (w082672 u))

theorem w582167 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, β i μ ≤ ϱ) {L L' : w131897 → ZMod (p ^ n)}
    (h : w369767 (v908891 L L')) : w831599 L (w888111 D c β L L') = w901719 D n ((fun _ _ => c) ⊓ β) L := by
  rw [w542026 (Z := L) (Z' := w922780 p n ∘ L) (fun _ _ e => (w922780 p n).injective e)
    (fun _ _ e => congrArg (w922780 p n) e), ← w747153]
  exact w517400 D hβ (fun _ => w485894.const c) h0 w041845 (w775807 h)

theorem w242761 (hp : 3 ≤ p) {x : w583508 W (n + 1)} (hx : Eqv x)
    (w305471 : ∀ L, w369767 L → w623087 (w532075 W (n + 1) L) (x L) (w901719 D (n + 1) β L))
    {L L' : w131897 → ZMod (p ^ (n + 1))} (h : w369767 (v908891 L L')) :
    w623087 (w075987 W (n + 1) ![L, L']) (w131330 c x L L') (w888111 D c β L L') := by
  have hL : w369767 fun ω => L ω + L' ω := w949131 (w082672 h)
  have one : ∀ _ : ℕ, w485894 p 1 := fun _ => w485894.const 1
  have w772004 : w901719 D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • w851296 W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (w625531 one one c hL).2.1, w918709 hL]
  have w238992 : w369767 fun ω α => ![L, L'] α ω := by
    convert w523873 h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have w702372 : v957874 (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [v957874, g, Fin.sum_univ_two]
  have l1 : v957874 (g 1) ![L, L'] = L' := by funext ω; simp [v957874, g, Fin.sum_univ_two]
  have ch := w667821 (D := D) w238992 g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => w485894.const c, hβ⟩)
    ![c • w851296 W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, w702372]; exact (w140289 _).1.smul c _ (w866599 hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.v062926 (w949131 h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, w702372, w772004]; simp [w623087, w831518],
      by simp only [Matrix.cons_val_one, l1]; exact w305471 L' (w949131 h)⟩) hp
  rw [w540025, w540025] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [w131330, w325222, w661912 (x L'), w661912 (w381257 _ fun i => D.w173384 (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [w020511, v957874, g, Fin.sum_univ_two, w906325, w548252]

omit [W.IsDense] in
theorem w364542 {Ξ w264715 : W.M.F} (w224517 : w560912.w880964 Ξ w264715) {L L' : w131897 → ZMod (p ^ n)}
    (h : w369767 (v908891 L L'))
    (w990904 : ∀ i < n, ∀ y, v050344 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) y → w560912.w746031 Ξ w264715 y) :
    w560912.w746031 Ξ w264715 (w888111 D c β L L') := by
  have cone := (w015067 W.mass w224517).cone
  have hd : ∀ i < n, w369767 (v908891 (w117678 p i ∘ L) (w117678 p i ∘ L')) := fun i hi =>
    w250976.2 ⟨(w812984 h).comp (w898873 hi), (w949131 h).comp (w898873 hi),
      (w882778 h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [w325222 D c β L L']
  refine cone.box _ (w848504.w381257 cone fun i hi => ?_) _ (w848504.w381257 cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact w990904 i hi _ (v050344.mono (Eqv.v062926 (D.eqv _ (hβ i))
      (w949131 (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact w990904 i hi _ (v050344.mono (Eqv.v062926 (D.eqv _ (w485894.const c))
      (w949131 (w082672 (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem w565446 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : v050344 (E a) x) (hy : v050344 (E a) y) :
    w831518 (w075987 W n E) x y = w831518 (w532075 W n (E a)) x y := by
  have hF : w369767 fun ω (k : σ × Fin n) => (w117678 p k.2 ∘ E k.1) ω :=
    hE.comp (w546029 ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (w510632 n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, w252960, -⟩ := D.flat hF
  have w405995 := (w834876.1 hE).1
  have w596062 : ∀ α, w532075 W n (E α) ∈ 𝒦 := fun α => (w862102 flat).w381257 fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← w918709 (D := D) ((w405995 α).comp (w884073 hi.le))]
    exact (w862102 flat).w381257 fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show w117678 p k ∘ v040221 p i ∘ E α = w117678 p k ∘ E α from funext fun ω => w480008 hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (w485894.const 1)
  have fix : ∀ α, v050344 (E α) (w532075 W n (E α)) := fun α => (w077661 n).v062926 (w405995 α)
  rw [w075987, ← Finset.insert_erase (Finset.mem_univ a),
    w665105 flat (Finset.notMem_erase a _) fun α _ => w596062 α]
  refine w980544 (w426155 hE a).symm (w252960 _ ((w862102 flat).w381257 fun α _ => w596062 α)).1
    ((w140289 _).1.w381257 fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem v645221 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, β i μ ≤ ϱ) {x : w583508 W (n + 1)}
    (hx : Eqv x)
    (w305471 : ∀ L, w369767 L → w623087 (w532075 W (n + 1) L) (x L) (w901719 D (n + 1) β L))
    {E : ℕ → w131897 → ZMod (p ^ (n + 1))} (hE : w095390 E) :
    w225675 (v551651 W c x (E 0)) ^ 2 +
      w831518 (w532075 W (n + 1) (E 0)) (v551651 W c x (E 0))
          (w901719 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        w225675 (w901719 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : w369767 (E 0) := w812984 (hE.v908891 zero_ne_one)
  have hy' := hE.w460872 (z := w888111 D c β) fun g L L' h => w268635 D c hβ g L L' h
  rw [w582167 D c hβ h0 w041845 (hE.v908891 zero_ne_one)] at hy'
  refine w279383 (hE.w081714 hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := w264918 Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.w503276 ind.symm
  obtain ⟨w264715, w224517, -, -, -, w990904⟩ :=
    w713188 (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, w264715, w224517, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact w364542 D c hβ w224517 (hE.v908891 (by omega : 0 ≠ i + 1)) fun j hj y hy => w990904 j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.v908891 (by omega : 0 ≠ i + 1)
    have w962180 := w242761 D c hβ hp hx w305471 hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : w328301, g • z (E 0) (E (i + 1)) = z (w205776 g (E 0)) (w205776 g (E (i + 1)))) →
          v050344 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show w205776 g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show w205776 g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (w827520 (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => w783331 hx c g _ _ hp2)
      (fx fun g => w268635 D c hβ g _ _ hp2)).2 ?_
    convert w962180 using 2
    funext β
    fin_cases β <;> rfl
  · exact (w565446 D hU ⟨0, by omega⟩ ((w325495 hx c).v062926 u0)
      ((w309439 fun i => (w485894.const c).min (hβ i).1).eqv.v062926 u0)).ge

end w357961.w534253.w357961.w080701.w115140
