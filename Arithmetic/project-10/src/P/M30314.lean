module

public import P.M85481
public import P.M65247
public import P.M46146
import P.M69934
import P.M60539

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560

section w369767
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → w131897 → Γ}

theorem w369767.v122109 (hE : w369767 fun ω α => E α ω) (α : σ) : w369767 (E α) := (w834876.1 hE).1 α

theorem w369767.v182645 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : w369767 fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : w369767 fun ω t => E (i t) ω :=
  hE.comp (w904530 (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem w369767.w589678 (hE : w369767 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : w369767 (v908891 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (w546029 (Equiv.funSplitAt a Γ))
  (w250976.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem w229916 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → w131897 → ZMod p, w369767 fun ω α => E α ω :=
  ⟨_, w750216 (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem w369767.w855205 {E' : σ → w131897 → Γ} (hE : w369767 fun ω α => E α ω) (w745764 : w369767 fun ω α => E' α ω) :
    ∃ g : w328301, ∀ α, w080701.w205776 g (E α) = E' α :=
  (conj' hE.1 w745764.1 fun c => (hE.2 c).trans (w745764.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end w369767

theorem w464872 {L : Type} [w694147 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : w560912.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → w560912 L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (w381257 s x) := by
  simp only [← Finset.sum_map_toList, w381257]
  induction s.toList with
  | nil => exact Φ.v665726
  | cons a l ih => exact Φ.add (h a) ih

section w568926
variable {K : Type} [Field K] {M N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ S : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit S) = w322504.w553964 S)

theorem w297091 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    w322504.w842033 φ hφ (w381257 s x) = w381257 s fun α => w322504.w842033 φ hφ (x α) := by
  simp only [w381257]
  induction s.toList with
  | nil => exact w322504.w608777 φ hφ
  | cons a l ih => exact (w322504.w127528 φ hφ _ _).trans (congrArg _ ih)

theorem w186187 (x : M.F) : (w322504.w842033 φ hφ x).v008408 = x.v008408 := w560912.w311355 _ _ _ x

theorem w312190 (x y : M.F) (a : ℝ) : w560912.w848562 (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) a = w560912.w848562 x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (w560912.w514415 _ _ _ (fun A B => φ.w102243 A B) x y)

theorem w579104 {J : Type} {x x' : J → M.F} (h : w560912.w469112 x x') :
    w560912.w469112 (fun j => w322504.w842033 φ hφ (x j)) fun j => w322504.w842033 φ hφ (x' j) :=
  ⟨fun j => (w322504.w699730 φ hφ).2 (h.w224517 j), fun i j =>
    ⟨w322504.w391645 φ hφ (h.w224517 i) (h.w990904 i j).1, w322504.w391645 φ hφ (h.w224517 i) (h.w990904 i j).2⟩⟩
end w568926

section Model
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type}

theorem w623208 (g : w328301) (x y : W.M.F) (a : ℝ) : w560912.w848562 (g • x) (g • y) a = w560912.w848562 x y a :=
  w312190 (W.act.hom g) (W.w610832 g Unit) x y a

theorem v050344.w518788 {Z : w131897 → Γ} {y z : W.M.F} (hy : v050344 Z y) (hz : v050344 Z z) (a b : ℝ) :
    v050344 Z (w560912.v777704 (y.step a ⊓ z.step b) : W.M.F) ∧ v050344 Z (w560912.v777704 (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : w328301) (S : W.M.Sub Unit), g • (w560912.v777704 S : W.M.F) = w560912.v777704 ((W.act.hom g).app Unit S) :=
    fun g S => w560912.w051598 _ (W.w610832 g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, v747052.Hom.w102243, ← W.w372066, ← W.w372066, ← W.v050755, ← W.v050755, hy g hg, hz g hg]
  · rw [ind, v747052.Hom.w107827, ← W.w372066, ← W.w372066, ← W.v050755, ← W.v050755, hy g hg, hz g hg]

theorem w475391 [W.IsDense] {E : w131897 → Γ} {Z : w131897 → Δ} (h : Indep E Z) {y : W.M.F} (hy : v050344 Z y) (a b : ℝ) :
    val ((w851296 W E).step a ⊓ y.step b) = val ((w851296 W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have on : v973332.w662836 (Setoid.ker (w205776 B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change w253013 B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := v777704 (U := (B.g⁻¹ • w851296 W E).step a)
    ⟨_, a, w437213 (h.1.w205776 _), w142571.w861120 on, by rw [w700113 _ h.1]; rfl⟩ (hy.v187697 hB' b)
  rw [v747052.Sub.w972527, W.v050755, W.v050755, W.w372066, W.w372066, ← v747052.Hom.w102243, W.w610832, W.w610832,
    W.w610832] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
namespace v873289
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p} {e : w131897 → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem w894893 : IsFiniteMeasure D.m := D.w550038.1
theorem w122488 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.w550038.2.1

theorem w860599 (hγ : w485894 p γ) (hγ' : w485894 p γ') (he : w369767 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.w173384 γ e = D.w173384 γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.w122488) h)

theorem w969973 (hγ : w485894 p γ) (he : w369767 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.w173384 (γ ∘ w645499 p √q) e = D.w173384 γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.w860599 (hγ.w645499 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (w626233 n hμ)

theorem w375710 (hγ : w485894 p γ) (hγ' : w485894 p γ') (he : w369767 e) :
    dist (D.w173384 γ e) (D.w173384 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.w894893
  have h := hγ.v554432 D.w122488
  have h' := hγ'.v554432 D.w122488
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [v758105, ← w206583, ← w206583, D.w360990 hγ hγ he, D.w360990 hγ' hγ' he, D.w360990 hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def w228578 (γ : σ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod p) : W.M.F := w381257 Finset.univ fun α => D.w173384 (γ α) (E α)

omit [W.IsDense] in
theorem w858387 (hγ : w485894 p γ) (hE : w369767 fun ω α => E α ω) (α : σ) :
    v050344 (fun ω α => E α ω) (D.w173384 γ (E α)) :=
  ((D.eqv γ hγ).v062926 (hE.v122109 α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem w298725 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α)) (hE : w369767 fun ω α => E α ω) :
    v050344 (fun ω α => E α ω) (D.w228578 γ E) := (w140289 _).1.w381257 fun α _ => D.w858387 (hγ α) hE α

omit [W.IsDense] in
theorem w979108 (g : w328301) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α)) (hE : w369767 fun ω α => E α ω) :
    g • D.w228578 γ E = D.w228578 γ fun α => w205776 g (E α) := by
  simp only [w228578, w093033, fun α => D.eqv _ (hγ α) g _ (hE.v122109 α)]

theorem w939551 (hγ : w485894 p γ) (hE : w369767 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : v050344 (fun ω t => E (i t) ω) y) : w530770 (D.w173384 γ (E a)) y = 0 :=
  w145035 (hE.w589678 hi) ((D.w228972 hγ).w252960 _ (hE.v122109 a)) ((D.eqv γ hγ).v062926 (hE.v122109 a)) hy

theorem w079459 (hE : w369767 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, w485894 p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : w560912.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.w173384 (γ j) (E (a j))) := by
  obtain ⟨E', w745764⟩ := w229916 p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.v440608 (fun _ => 1) (fun _ => one_pos) hE w745764
  have all := w579104 φ hφ comm
  have sub : w560912.w469112 (fun j => w322504.w842033 φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => w322504.w842033 φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.w224517 _, fun _ _ => all.w990904 _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.w079459
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : w560912.Flat (W.M.Sub Unit) ν}

theorem w396899 (hγ : w485894 p γ) (he : w369767 e) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) {y z : W.M.F}
    (w971534 : v050344 Z y) (w001209 : v050344 Z z) (w981868 : w530770 (D.w173384 γ e) y = 0) (w438876 : w530770 (D.w173384 γ e) z = 0) {f g h : Ω → ℝ}
    (w949345 : Φ.Rep f (D.w173384 γ e)) (ry : Φ.Rep g y) (w744206 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, v050344 Z u → 0 ≤ w530770 u (D.w173384 γ e) := fun u hu =>
    (w398690 (D.w228972 hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.w982659 w512847)).trans_eq (w044525 _ _)
  have steps : ∀ u : W.M.F, v050344 Z u → w530770 (D.w173384 γ e) u = 0 → ∀ a, w530770 (w560912.v777704 (u.step a)) (D.w173384 γ e) = 0 :=
    fun u hu h0 => w560912.w998341 ((D.w228972 hγ).w252960 e he).v463997
      (fun a => by simpa using pos _ (hu.w518788 hu a a).1) ((w044525 _ _).trans h0)
  exact w560912.Flat.w396899 w949345 ry w744206 (fun a b => pos _ (w971534.w518788 w001209 a b).1)
    (fun a b => pos _ (w971534.w518788 w001209 a b).2) (steps y w971534 w981868) (steps z w001209 w438876) hF int

theorem w093681 (hγ : w485894 p γ) (he : w369767 e) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) {y z : W.M.F}
    (w971534 : v050344 Z y) (w001209 : v050344 Z z) (w981868 : w530770 (D.w173384 γ e) y = 0) (w438876 : w530770 (D.w173384 γ e) z = 0) {f g h : Ω → ℝ}
    (w949345 : Φ.Rep f (D.w173384 γ e)) (ry : Φ.Rep g y) (w744206 : Φ.Rep h z) (a : ℝ) :
    w560912.w848562 (D.w173384 γ e ⊞₂ y) z a = w560912.w848562 (D.w173384 γ e) z a + w560912.w848562 y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.w766448 w744206 measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.w396899 hγ he w512847 w971534 w001209 w981868 w438876 w949345 ry w744206
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp w949345).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact w560912.Flat.w093681 w949345 ry w744206 a ((integral_indicator hA).symm.trans this)

theorem w573967 (hγ : w485894 p γ) (he : w369767 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.w173384 γ e).v008408 := by
  obtain ⟨ϱ, w041845⟩ := hγ.v084641
  have hc : w485894 p ((fun _ => ϱ) - γ) := (w485894.const ϱ).v121055 hγ.1
  have one : w485894 p 1 := w485894.const 1
  have total : D.w173384 γ e ⊞₂ D.w173384 ((fun _ => ϱ) - γ) e = ϱ • w851296 W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.w860599 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (w041845 μ hμ)]
  have w987722 : ∀ x : W.M.F, IsProbabilityMeasure x.v008408 := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((w560912.w501527 x).trans W.mass)⟩
  have := w987722 (D.w173384 γ e)
  have := w987722 (ϱ • w851296 W e)
  have fix := (D.eqv γ hγ).v062926 he
  refine w298863 (μ' := (ϱ • w851296 W e).v008408) ((w560912.w292617 _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ w560912.w359561 (fun a => ?_) c) n
  · rw [w560912.w946504, w720462 he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.w228972 hγ).w252960 e he).v463997.trans ((w386961 he.1).smul ϱ).v463997.symm
  · rw [w044525]
    simpa using w398690 (D.w228972 hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.w518788 fix a a).1.w982659 he.1)

omit [IsFiniteMeasure ν] in
theorem w376654 (hγ : w485894 p γ) (he : w369767 e) {f : Ω → ℝ} (w949345 : Φ.Rep f (D.w173384 γ e)) : w972188 ν f :=
  ⟨Φ.w766448 w949345, fun n => (w560912.Flat.w664658 w949345 (by fun_prop)).1 (D.w573967 hγ he n)⟩
end v873289

end w357961.w080701
