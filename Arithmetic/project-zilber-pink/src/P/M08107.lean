module

public import P.M21017
public import P.M65247
public import P.M46146
import P.M69934
import P.M60539

namespace w357961.w534253.w357961.w080701.Eqv
export _root_.w357961.w080701.Eqv (v062926)
end w357961.w534253.w357961.w080701.Eqv
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w664926 w099624)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (w982659 v187697)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.w521195
export _root_.w357961.w080701.w521195 (v463997 smul)
end w357961.w534253.w357961.w080701.w521195
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (w503276 mono)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w117804 w145035 w904530 w093033 v777704 w398690)
export _root_.w357961.w080701 (w651897 w720462 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w910652
export _root_.w357961.w080701.w910652 (v154376)
end w357961.w534253.w357961.w080701.w910652
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (H w205776)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

section w369767

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → w131897 → Γ}

theorem w369767.v122109 (hE : w369767 fun ω α => E α ω) (α : σ) : w369767 (E α) := (w834876.mp hE).1 α

theorem w369767.v182645 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : w369767 fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : w369767 fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact w369767.comp hE (w904530 f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem w369767.w589678 (hE : w369767 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (w250976.mp (w063112.w523873 hE (Equiv.funSplitAt a Γ) :
      w369767 (v908891 (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem w229916 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → w131897 → ZMod p, w369767 fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, w750216 (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem w369767.w855205 {E' : σ → w131897 → Γ} (hE : w369767 fun ω α => E α ω)
    (w745764 : w369767 fun ω α => E' α ω) : ∃ g : w328301, ∀ α, w080701.w205776 g (E α) = E' α :=
  (conj' hE.1 w745764.1 (w063112.w664926 hE w745764)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end w369767

theorem w464872 {L : Type} [w694147 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : w560912.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → w560912 L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (w381257 s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => w903466.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using w560912.Flat.v665726 Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [w381257, Finset.sum_toList] using key s.toList

section w568926

variable {K : Type} [Field K] {M N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ S : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit S) = w322504.w553964 S)

theorem w297091 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    w322504.w842033 φ hφ (w381257 s x) = w381257 s fun α => w322504.w842033 φ hφ (x α) := by
  unfold w381257
  induction s.toList with
  | nil => exact w322504.w608777 φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w322504.w127528, ih]

theorem w186187 (x : M.F) : (w322504.w842033 φ hφ x).v008408 = x.v008408 := w322504.w186187 φ hφ x

theorem w312190 (x y : M.F) (a : ℝ) :
    w560912.w848562 (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) a = w560912.w848562 x y a := by
  unfold w560912.w848562 w322504.w842033
  rw [w560912.w514415 _ _ _ φ.w102243]

theorem w579104 {J : Type} {x x' : J → M.F} (h : w560912.w469112 x x') :
    w560912.w469112 (fun j => w322504.w842033 φ hφ (x j)) fun j => w322504.w842033 φ hφ (x' j) :=
  ⟨fun j => w322504.w253856 φ hφ (h.w224517 j), fun i j =>
    ⟨w322504.w391645 φ hφ (h.w224517 i) (h.w990904 i j).1,
      w322504.w391645 φ hφ (h.w224517 i) (h.w990904 i j).2⟩⟩

end w568926

section Model

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type}

theorem w623208 (g : w328301) (x y : W.M.F) (a : ℝ) :
    w560912.w848562 (g • x) (g • y) a = w560912.w848562 x y a :=
  w312190 (W.act.hom g) (W.w610832 g Unit) x y a

theorem v050344.w518788 {Z : w131897 → Γ} {y z : W.M.F} (hy : v050344 Z y) (hz : v050344 Z z) (a b : ℝ) :
    v050344 Z (w560912.v777704 (y.step a ⊓ z.step b) : W.M.F) ∧
      v050344 Z (w560912.v777704 (y.step a ⊔ z.step b) : W.M.F) := by
  have w424931 : ∀ {x : W.M.F}, v050344 Z x → ∀ g : ↥w328301, w205776 g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← w058570.w372066, ← w058570.v050755, hx g hg]
  constructor <;> intro g hg <;>
  · rw [w058570.v050755]
    unfold w058570.v481252 w322504.w842033
    rw [w560912.w051598]
    simp only [OrderHom.coe_mk, v747052.Hom.w102243, v747052.Hom.w107827, w424931 hy g hg, w424931 hz g hg]

theorem w475391 [W.IsDense] {E : w131897 → Γ} {Z : w131897 → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : v050344 Z y) (a b : ℝ) :
    val ((w851296 W E).step a ⊓ y.step b) = val ((w851296 W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.w503276 h
  have w096294 : w117804 W B.I (B.g⁻¹ • y) := v050344.v187697 hy hoff
  have hY : v973332.w662836 (Setoid.ker (w205776 B.g⁻¹ E)) B.I := by
    unfold v973332.w662836
    rw [← v973332.w529775 (B.g : Equiv.Perm w131897), ← w651897, w063112.w099624]
    exact hon
  have hF : B.g⁻¹ • w851296 W E = w851296 W (w205776 B.g⁻¹ E) := w700113 B.g⁻¹ h.1
  have w424931 : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (w851296 W (w205776 B.g⁻¹ E)).step a ∈ w127576 w142571.v818032 W.F B.I :=
    ⟨w142571.F (Setoid.ker (w205776 B.g⁻¹ E)), a, ⟨B.I, w142571.w861120 hY⟩, w142571.w861120 hY, rfl⟩
  have key := v777704 hU (ι := Unit) (w096294 b)
  rw [v747052.Sub.w972527] at key
  calc val ((w851296 W E).step a ⊓ y.step b)
      = w322504.w553964 ((B.g⁻¹ • y).step b ⊓ (w851296 W (w205776 B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← w424931, ← w424931, ← v747052.Hom.w102243, W.w610832]
        rfl
    _ = val ((w851296 W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← w424931, ← w424931, W.w610832, W.w610832]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

namespace v873289

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p} {e : w131897 → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem w894893 : IsFiniteMeasure D.m := (v873289.w550038 D).1

theorem w122488 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (v873289.w550038 D).2.1

theorem w860599 (hγ : w485894 p γ) (hγ' : w485894 p γ') (he : w369767 e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.w173384 γ e = D.w173384 γ' e := by
  refine v873289.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (v873289.w550038 D).2.1

theorem w969973 (hγ : w485894 p γ) (he : w369767 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.w173384 (γ ∘ w645499 p √q) e = D.w173384 γ e := by
  have w432456 : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [w432456]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.w860599 (w485894.w645499 hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, w626233 n hμ]

theorem w375710 (hγ : w485894 p γ) (hγ' : w485894 p γ') (he : w369767 e) :
    dist (D.w173384 γ e) (D.w173384 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := v873289.w550038 D
  have : IsFiniteMeasure D.m := hm.1
  have w674330 := w910652.v154376 hm.2.1 hγ hγ
  have w399631 := w910652.v154376 hm.2.1 hγ' hγ'
  have w514551 := w910652.v154376 hm.2.1 hγ hγ'
  rw [w903466.v758105, ← w903466.w206583, ← w903466.w206583, v873289.w360990 D hγ hγ he,
    v873289.w360990 D hγ' hγ' he, v873289.w360990 D hγ hγ' he, ← integral_add w674330 w399631,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact w674330.add w399631
  · exact w514551.const_mul 2

def w228578 (γ : σ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod p) : W.M.F :=
  w381257 Finset.univ fun α => D.w173384 (γ α) (E α)

omit [W.IsDense] in
theorem w858387 (hγ : w485894 p γ) (hE : w369767 fun ω α => E α ω) (α : σ) :
    v050344 (fun ω α => E α ω) (D.w173384 γ (E α)) :=
  v050344.mono (Eqv.v062926 (D.eqv γ hγ) (w369767.v122109 hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem w298725 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α)) (hE : w369767 fun ω α => E α ω) :
    v050344 (fun ω α => E α ω) (D.w228578 γ E) := fun g hg => by
  unfold v873289.w228578; rw [w093033]
  exact congrArg _ (funext fun α => D.w858387 (hγ α) hE α g hg)

omit [W.IsDense] in
theorem w979108 (g : w328301) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α))
    (hE : w369767 fun ω α => E α ω) : g • D.w228578 γ E = D.w228578 γ fun α => w205776 g (E α) := by
  unfold v873289.w228578; rw [w093033]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (w369767.v122109 hE α))

theorem w939551 (hγ : w485894 p γ) (hE : w369767 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : v050344 (fun ω t => E (i t) ω) y) :
    w530770 (D.w173384 γ (E a)) y = 0 :=
  w145035 (w369767.w589678 hE hi) ((v873289.w228972 D hγ).w252960 _ (w369767.v122109 hE a))
    (Eqv.v062926 (D.eqv γ hγ) (w369767.v122109 hE a)) hy

theorem w079459 (hE : w369767 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, w485894 p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : w560912.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.w173384 (γ j) (E (a j))) := by
  obtain ⟨E', w745764⟩ := w229916 p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    v873289.v440608 D (fun _ => 1) (fun _ => Nat.one_pos) hE w745764
  have hc' : w560912.w469112 (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.w224517 _, fun _ _ => hc.w990904 _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := w560912.w469112.w079459 (w579104 φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem w369327 {γ : ℝ → ℝ≥0} {e : w131897 → ZMod p} (hγ : w485894 p γ) (he : w369767 e)
    {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) {u : W.M.F} (hu : v050344 Z u) : 0 ≤ w530770 (D.w173384 γ e) u :=
  w398690 (v873289.w228972 D hγ) (v873289.le D hγ hγ fun _ _ => le_rfl) he
    (v050344.w982659 hu w512847)

omit [W.IsDense] in
private theorem w623990 {Δ : Type} {Z : w131897 → Δ} {y : W.M.F} (hy : v050344 Z y) (a : ℝ) :
    v050344 Z (w560912.v777704 (y.step a) : W.M.F) := by
  simpa using (v050344.w518788 hy hy a a).1

private theorem w435084 {γ : ℝ → ℝ≥0} {e : w131897 → ZMod p} (hγ : w485894 p γ)
    (he : w369767 e) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) {y : W.M.F} (hy : v050344 Z y)
    (h0 : w530770 (D.w173384 γ e) y = 0) (a : ℝ) : w530770 (w560912.v777704 (y.step a) : W.M.F) (D.w173384 γ e) = 0 :=
  w560912.w998341 (w521195.v463997 ((v873289.w228972 D hγ).w252960 e he))
    (fun b => by rw [w903466.w044525]; exact w369327 D hγ he w512847 (w623990 hy b))
    (by rw [w903466.w044525]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : w560912.Flat (W.M.Sub Unit) ν}

theorem w396899 (hγ : w485894 p γ) (he : w369767 e) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    {y z : W.M.F} (w971534 : v050344 Z y) (w001209 : v050344 Z z) (w981868 : w530770 (D.w173384 γ e) y = 0)
    (w438876 : w530770 (D.w173384 γ e) z = 0) {f g h : Ω → ℝ} (w949345 : Φ.Rep f (D.w173384 γ e)) (ry : Φ.Rep g y)
    (w744206 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := v050344.w518788 w971534 w001209
  exact w560912.Flat.w396899 w949345 ry w744206
    (fun a b => by rw [w903466.w044525]; exact w369327 D hγ he w512847 (hfix a b).1)
    (fun a b => by rw [w903466.w044525]; exact w369327 D hγ he w512847 (hfix a b).2)
    (w435084 D hγ he w512847 w971534 w981868) (w435084 D hγ he w512847 w001209 w438876) hF int

theorem w093681 (hγ : w485894 p γ) (he : w369767 e) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    {y z : W.M.F} (w971534 : v050344 Z y) (w001209 : v050344 Z z) (w981868 : w530770 (D.w173384 γ e) y = 0)
    (w438876 : w530770 (D.w173384 γ e) z = 0) {f g h : Ω → ℝ} (w949345 : Φ.Rep f (D.w173384 γ e)) (ry : Φ.Rep g y)
    (w744206 : Φ.Rep h z) (a : ℝ) :
    w560912.w848562 (D.w173384 γ e ⊞₂ y) z a = w560912.w848562 (D.w173384 γ e) z a + w560912.w848562 y z a := by
  refine w560912.Flat.w093681 w949345 ry w744206 a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.w766448 w744206 measurableSet_Ici
  have w990265 : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, w990265]
  exact D.w396899 hγ he w512847 w971534 w001209 w981868 w438876 w949345 ry w744206
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (w990265 ▸ ((Φ.memLp w949345).integrable_mul (Φ.memLp ry)).indicator hA)

theorem w573967 (hγ : w485894 p γ) (he : w369767 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.w173384 γ e).v008408 := by
  obtain ⟨ρ, hle⟩ := hγ.v084641
  have hγ' : w485894 p (fun μ => ρ - γ μ) := (w485894.const ρ).v121055 hγ.1
  have w313712 : w485894 p (1 : ℝ → NNReal) := w485894.const 1
  have w046396 : w903466.box (D.w173384 γ e) (D.w173384 (fun μ => ρ - γ μ) e) = ρ • w851296 W e := by
    rw [← v873289.add D hγ hγ' he,
      D.w860599 (hγ.add hγ') (w313712.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      v873289.smul D w313712 he, D.one e he]
  have hfix : v050344 e (D.w173384 γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have w734129 := w560912.w359561 (x := D.w173384 γ e) (y := D.w173384 (fun μ => ρ - γ μ) e)
    (fun a => by rw [w903466.w044525]; exact w369327 D hγ' he he.1 (w623990 hfix a))
  rw [w046396] at w734129
  have w451795 := w720462 (W := W) he.1
  have w749115 : w357961.v296260 (W.M.Sub Unit) = 1 := by rw [← w560912.w501527 (w851296 W e), w451795]; simp
  have w300820 : ∀ x : W.M.F, IsProbabilityMeasure x.v008408 := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [w560912.w501527, w749115])
  have w850081 : ∀ x : W.M.F, w521195 x → ∫ t, t ∂x.v008408 = 0 := fun x hx => w521195.v463997 hx
  refine w298863 (μ := (D.w173384 γ e).v008408) (μ' := (ρ • w851296 W e).v008408) ?_ ?_ ?_
    w734129 n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (w560912.w811940 _ _)
  · intro s
    rw [w560912.w946504, w451795, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [w850081 _ ((v873289.w228972 D hγ).w252960 e he), w850081 _ (w521195.smul (w386961 he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem w376654 (hγ : w485894 p γ) (he : w369767 e) {f : Ω → ℝ} (w949345 : Φ.Rep f (D.w173384 γ e)) :
    w972188 ν f :=
  ⟨Φ.w766448 w949345, fun n => (w560912.Flat.w664658 w949345 (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.w573967 hγ he n)⟩

end v873289

end w357961.w534253.w357961.w080701
