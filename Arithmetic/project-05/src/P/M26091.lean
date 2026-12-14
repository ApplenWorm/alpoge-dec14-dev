module

public import P.M12329
public import P.M94857

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} 

section w369767
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : w131897 → Γ} {E' w384364 : w131897 → Δ}
theorem w369767.conj (h₀ : w369767 E₀) (h : w369767 E) : ∃ g : w328301, w080701.w205776 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem w369767.w058781 (h₀ : w369767 (v908891 E₀ w384364)) (h : w369767 (v908891 E E')) :
    ∃ g : w328301, w080701.w205776 g E₀ = E ∧ w080701.w205776 g w384364 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem w369767.v206528 (h : w369767 (v908891 E E')) : w369767 E := (w250976.1 h).1
theorem w369767.snd (h : w369767 (v908891 E E')) : w369767 E' := (w250976.1 h).2.1
theorem w369767.v255836 (h : w369767 (v908891 E E')) : Indep E E' := (w250976.1 h).2.2
theorem w369767.swap (h : w369767 (v908891 E E')) : w369767 (v908891 E' E) := h.comp (w546029 (Equiv.prodComm Γ Δ))
theorem w369767.w381272 (h : w369767 (v908891 E E')) (e : Δ → Γ ≃ Γ) : w369767 (v908891 (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (w546029 (Equiv.prodCongrLeft e))
theorem w369767.w153800 [AddCommGroup Γ] (h : w369767 (v908891 E E')) (κ : Δ → Γ) :
    w369767 (v908891 (fun ω => E ω + κ (E' ω)) E') := h.w381272 fun c => Equiv.addRight (κ c)
theorem w369767.w224264 {E' : w131897 → Γ} (h : w369767 (v908891 E E')) : w369767 fun ω α => ![E, E'] α ω := by
  convert h.comp (w546029 (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem w369767.w763413 (h : w369767 E) : ∃ B : w036615, B.Is E := by
  obtain ⟨Z, -, ind⟩ := w264918 Unit h.1
  exact (h.w503276 ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : w058570 K} {x y : (w131897 → Γ) → W.M.F}
theorem Eqv.w360990 (hx : Eqv x) (hy : Eqv y) (h₀ : w369767 E₀) (h : w369767 E) : w530770 (x E) (y E) = w530770 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, w446982]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [w497732, hx g E hE, hy g E hE]
theorem Le.v113715 [AddCommGroup Γ] (hx : Le x x) {ϱ w457498 : ℝ≥0} (w041845 : ϱ ≤ w457498) :
    Le (fun E => ϱ • x E) fun E => w457498 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le w041845
  rw [← w493080, ← w493080, hx.smul ϱ E E' hE]
end w369767

open w151609
namespace w439512
theorem w580187 (x : ZMod (p ^ (j + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [w117678, ZMod.natCast_val]
theorem w140190 (i : ℕ) : w135277 (v663444 i : w617383 p j) ≠ 0 := by simp [w688438]
theorem w858698 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) := w501424 (w479567 g i)
theorem w575947 (i : ℕ) : w369767 (w864189 (v663444 i : w617383 p j)) := w501424 (w140190 i)
theorem w533845 (g : w234091 p j) : w369767 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) :=
  (w407738 g Fin.valEmbedding).comp (w546029 (finTwoArrowEquiv _))
theorem w787784 {a b : w617383 p j} (h : LinearIndependent (ZMod p) ![w135277 a, w135277 b]) :
    ∃ g : w234091 p j, v099498 g 0 = a ∧ v099498 g 1 = b := by
  have e : (fun i => w135277 (![a, b] i)) = ![w135277 a, w135277 b] := by
    funext i
    fin_cases i <;> rfl
  exact (w911203 ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end w439512
open w439512
theorem Eqv.w371603 {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w687699 _ w509575 g • x (w864189 a) = x (w864189 (g.1 a)) := by
  rw [hx _ _ (w501424 ha), w257700 _ w176721]
theorem Eqv.w629125 [W.IsDense] {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) {i i' : ℕ} (h : i ≠ i') :
    (w636091 w509575 g i).w932892 W (x (w864189 (v099498 g i'))) := by
  rw [w036615.w932892, ← hx.w371603 g (w140190 i'), w636091, inv_smul_smul]
  refine ((hx.v062926 (w575947 i')).w658189 (I := {v558972 (p ^ (j + 1)) (w509575 i')}) ?_).v187697 ?_
  · rw [w864189, w037283]
    intro ω ω' e
    rw [v724479, v724479, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (w509575.injective (congrArg Prod.snd e))

namespace w439512
theorem w269676 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    w381257 s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, w381257]
    rcases perm with e | e <;> simp [e, w661912 (u a)]
  · rw [show s = {a} by grind, w068635, hu b hb, w360789]
  · rw [show s = {b} by grind, w068635, hu a ha, w305512]
  · rw [show s = ∅ by grind, w715694, hu a ha, hu b hb, w360789]
theorem w180882 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (n n' : X) (c : ℝ≥0) : w499190 n n' c = c • n := by
  simp [w499190, Real.toNNReal_of_nonpos]
theorem w447330 (g : w234091 p j) (a b : ℝ≥0) : v821188 W w509575 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • w851296 W (w864189 (v099498 g 0)) ⊞₂ b • w851296 W (w864189 (v099498 g 1)) := by
  rw [v821188, w269676 zero_ne_one, (w022300 g 0).top, (w022300 g 1).top]
  · simp [w180882]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (w180882 _ _ 0).trans (w903466.v720974 _)
theorem w222033 (g : w234091 p j) (a : ℝ≥0) : v821188 W w509575 g (Finsupp.single 0 (a : ℝ)) = a • w851296 W (w864189 (v099498 g 0)) := by
  simpa using w447330 (W := W) g a 0
theorem w055356 (g : w234091 p j) (i : ℕ) : v821188 W w509575 g (Finsupp.single i (-1)) = (w636091 w509575 g i).v480196 W := by
  rw [v821188, Finsupp.support_single _ (by norm_num), w068635]
  simp [w499190, Real.toNNReal_of_nonpos]
end w439512
theorem w160238.v509008 {G : w583508 W j} {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) : u ∈ w996485 G g :=
  subset_closure ⟨β, hu⟩

end w357961.w080701
