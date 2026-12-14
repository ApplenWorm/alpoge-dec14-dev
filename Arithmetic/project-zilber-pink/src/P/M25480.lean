module

public import P.M95857

public import P.M94857

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w493080)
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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

section w369767

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : w131897 → Γ} {E' w384364 : w131897 → Δ}

theorem w369767.conj (h₀ : w369767 E₀) (h : w369767 E) : ∃ g : w328301, w080701.w205776 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem w369767.w058781 (h₀ : w369767 (v908891 E₀ w384364)) (h : w369767 (v908891 E E')) :
    ∃ g : w328301, w080701.w205776 g E₀ = E ∧ w080701.w205776 g w384364 = E' :=
  w063112.w058781 h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem w369767.v206528 (h : w369767 (v908891 E E')) : w369767 E := (w250976.1 h).1

theorem w369767.snd (h : w369767 (v908891 E E')) : w369767 E' := (w250976.1 h).2.1

theorem w369767.v255836 (h : w369767 (v908891 E E')) : Indep E E' := (w250976.1 h).2.2

theorem w369767.swap (h : w369767 (v908891 E E')) : w369767 (v908891 E' E) :=
  h.comp (w546029 (Equiv.prodComm Γ Δ))

theorem w369767.w381272 (h : w369767 (v908891 E E')) (e : Δ → Γ ≃ Γ) :
    w369767 (v908891 (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := w250976.1 h
  let ⟨v, w⟩ := i.w381272 u e
  w250976.2 ⟨v, u', w⟩

theorem w369767.w153800 [AddCommGroup Γ] (h : w369767 (v908891 E E')) (κ : Δ → Γ) :
    w369767 (v908891 (fun ω => E ω + κ (E' ω)) E') :=
  h.w381272 fun d => Equiv.addRight (κ d)

theorem w369767.w224264 {E' : w131897 → Γ} (h : w369767 (v908891 E E')) : w369767 fun ω α => ![E, E'] α ω := by
  convert h.comp (w546029 (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem w369767.w763413 (h : w369767 E) : ∃ B : w036615, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.w503276 (Z := fun _ => ()) (w188743 hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : w058570 K} {x y : (w131897 → Γ) → W.M.F}

theorem Eqv.w360990 (hx : Eqv x) (hy : Eqv y) (h₀ : w369767 E₀) (h : w369767 E) :
    w530770 (x E) (y E) = w530770 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, w446982]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [w497732, hx g E hE, hy g E hE]

theorem Le.v113715 [AddCommGroup Γ] (hx : Le x x) {ϱ w457498 : ℝ≥0} (w041845 : ϱ ≤ w457498) :
    Le (fun E => ϱ • x E) fun E => w457498 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le w041845
  simp only
  rw [← w493080, ← w493080, ← w658576, ← w658576, hx E E' hE]

end w369767

private theorem w574013 (g : w234091 p j) (l : ℕ) : (w636091 w509575 g l).top W = w851296 W (w864189 (v099498 g l)) := by
  unfold w036615.top w851296
  rw [w022300]

open w151609

namespace w439512

theorem w580187 (x : ZMod (p ^ (j + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [w117678]

theorem w140190 (i : ℕ) : w135277 (v663444 i : w617383 p j) ≠ 0 := by simp [w688438]

theorem w858698 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) := w501424 (w479567 g i)

theorem w575947 (i : ℕ) : w369767 (w864189 (v663444 i : w617383 p j)) := w501424 (w140190 i)

theorem w533845 (g : w234091 p j) : w369767 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) := by
  obtain ⟨c, hc⟩ := w841282 g
  have li := (w598981 (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := w606606 w509575 ![v099498 g 0, v099498 g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, w688438])
  exact this.comp (w546029 (piFinTwoEquiv _))

theorem w787784 {a b : w617383 p j} (h : LinearIndependent (ZMod p) ![w135277 a, w135277 b]) :
    ∃ g : w234091 p j, v099498 g 0 = a ∧ v099498 g 1 = b := by
  obtain ⟨g, hg⟩ := w911203 ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end w439512

open w439512

theorem Eqv.w371603 {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w687699 _ w509575 g • x (w864189 a) = x (w864189 (g.1 a)) := by
  rw [hx _ _ (w501424 ha), w257700 w509575 (w176721 (p := p) (j := j))]

theorem Eqv.w629125 [W.IsDense] {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) {i i' : ℕ}
    (h : i ≠ i') : (w636091 w509575 g i).w932892 W (x (w864189 (v099498 g i'))) := by
  have u := w858698 (1 : w234091 p j) i'
  have e : x (w864189 (v099498 g i')) = w687699 _ w509575 g • x (w864189 (v099498 1 i')) :=
    (hx.w371603 g (w479567 1 i')).symm
  rw [e, w036615.w932892, w636091, inv_smul_smul]
  refine ((hx.v062926 u).w658189 (I := {v558972 (p ^ (j + 1)) (w509575 i')}) fun ω ω' hω => ?_).v187697
    (Finset.disjoint_singleton.2 fun e => h (w509575.injective (congrArg Prod.snd e)))
  rw [w981806, w864189, v663444, w037283]
  unfold v724479
  rw [hω _ (by simp)]

namespace w439512

private theorem w853008 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : w381257 {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [w381257, h, w903466.w360789]
  exact w903466.w661912 _ _

theorem w269676 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : w381257 s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [w381257, w903466.w360789]
    · exact w853008 hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [w381257, hu, hab, w903466.w360789, w903466.w305512]

theorem w180882 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (n n' : X) (c : ℝ≥0) :
    w499190 n n' c = c • n := by
  simp [w499190, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), w903466.w360789]

theorem w447330 (g : w234091 p j) (a b : ℝ≥0) :
    v821188 W w509575 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • w851296 W (w864189 (v099498 g 0)) ⊞₂ b • w851296 W (w864189 (v099498 g 1)) := by
  unfold v821188
  rw [w269676 zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [w499190])]
  · simp [w180882, w574013]
  · contrapose! hi
    simp_all

theorem w222033 (g : w234091 p j) (a : ℝ≥0) :
    v821188 W w509575 g (Finsupp.single 0 (a : ℝ)) = a • w851296 W (w864189 (v099498 g 0)) := by
  simpa using w447330 (W := W) g a 0

theorem w055356 (g : w234091 p j) (i : ℕ) :
    v821188 W w509575 g (Finsupp.single i (-1)) = (w636091 w509575 g i).v480196 W := by
  simp [v821188, w381257, w499190, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end w439512

theorem w160238.v509008 {G : w583508 W j} {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) : u ∈ w996485 G g :=
  subset_closure ⟨β, hu⟩

end w357961.w534253.w357961.w080701
