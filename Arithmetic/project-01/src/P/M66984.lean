module

public import P.M26028
import P.M21307
import P.M60539
import P.M83693

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M N : w322504.{0} K}

structure v785806 (M N : w322504.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  w107827 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  w994276 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → w322504.w553964 (app ι A) - w322504.w553964 (app ι B) ≤ w322504.w553964 A - w322504.w553964 B
  w696044 : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem v785806.w827946 (π : v785806 M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.v663963 t) ≤ (π.app κ B).v663963 t :=
  v747052.Sub.w122697.1 ((π.w169061 t _).ge.trans ((π.app κ).mono (v747052.Sub.v142627 t B)))
private theorem v785806.w962411 (π : v785806 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.w107827 (π.w696044 ι)
private theorem v785806.w512915 (π : v785806 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (w264436 A) ≤ w264436 A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.w827946 _ _).trans (v747052.Sub.v698166 _ (h j)))
private theorem v785806.w968840 (π : v785806 M N) {k : ℕ} {D : v999155 M k} {D' : v999155 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.w977455 e e') ≤ D'.w977455 e e' := by
  have w868153 : ∀ e, π.app _ (D.w915440 e) ≤ D'.w915440 e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.w169061 _ _).trans_le ?_)
    rw [hg, hR]
    exact v747052.Sub.v146988 _ (π.w512915 fun j => hz v _)
  have w106245 : ∀ e e', π.app _ (D.w643321 e e') ≤ D'.w643321 e e' := fun e e' =>
    (π.w962411 _).trans_le (iSup_mono fun i => (π.w169061 _ _).trans_le (v747052.Sub.v146988 _ (w868153 e)))
  have w181890 : D'.w492462 = D.w492462 := by rw [v999155.w492462, v999155.w492462, hR]
  have hl : D'.w524508 = D.w524508 := by rw [v999155.w524508, v999155.w524508, hg, hR]
  rw [v999155.w977455, v999155.w977455, w181890, hl]
  exact (π.w827946 _ _).trans (v747052.Sub.v698166 _ (w106245 _ _))
private theorem w447613 [Infinite K] {k : ℕ} (D : v999155 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : v999155 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.v565840.v892529 p = D.v565840.v892529 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using w519466 D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem v785806.w907076 [Infinite K] (π : v785806 M N) {k : ℕ} (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.v565840.v892529 p).step a) ≤ (D'.v565840.v892529 p).step a := by
  obtain ⟨E, w349106, w957932, w126865, w081730⟩ := w447613 D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', w071950, w717791, w552345, w366091⟩ := w447613 D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := w552345.trans w126865.symm
  have idx : E'.v498322 a = E.v498322 a := by rw [v999155.v498322, v999155.v498322, v999155.w492462, v999155.w492462, hR]
  rw [← w081730, ← w366091, v999155.w567093, v999155.w567093, idx, v999155.w515711 _ _ hp, v999155.w515711 _ _ hp, π.w169061]
  exact v747052.Sub.v146988 _ (π.w968840 (by rw [w349106, w071950, hg]) hR (by rwa [w957932, w717791]) _ _)

abbrev v728589 (A B : M.Sub Unit) (h : B ≤ A) : w322504.{0} K := M.tow961244.v728589 A B h (w322504.w306537 _ _)
private theorem w634727 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (w264436 fun _ : ι => A) = A.pow ι :=
  v747052.Sub.ext fun x => (w380618 _ x).trans v747052.Sub.v998217.symm
private theorem w155391 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ v747052.w542747 A B (w322504.w991543 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ w264436 fun _ => A) ⊔ w264436 fun _ => B).1 := by
  rw [w634727, w634727, ← w179441.w645085 (h := h), w179441.w605476]
  rfl
theorem w242266 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (v728589 A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ v747052.w542747 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ w264436 fun _ => A) ⊔ w264436 fun _ => B).1 :=
  ⟨w322504.w991543 h, fun _ _ => w155391 h⟩
def v163401 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (v728589 A B h).Sub ι :=
  (w242266 A B h).choose ι
theorem w007417 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : v163401 A B h ι = w322504.w991543 h ι :=
  OrderHom.ext _ _ (funext fun S => w961244.v503235 (v747052.Sub.ext fun x =>
    ((w242266 A B h).choose_spec ι S x).trans (w155391 h S x).symm))
theorem w785871 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : w322504.w553964 (v163401 A B h ι S) =
    w322504.w553964 (M := M) (S ⊓ w264436 fun _ => A) - w322504.w553964 (M := M) (S ⊓ w264436 fun _ => B) := by
  rw [w007417, w634727, w634727]
  exact w322504.w188840 h S
theorem w318696 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (v163401 A B h ι) := by
  rw [w007417]
  exact w322504.w738957 h
theorem w179627 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : w023178 fun a => v163401 A B h Unit (x.step a) := by
  rw [w007417]
  exact (w322504.w482082 h x).w567275
def w346158 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (v728589 A B h).F := (w179627 A B h x).w392085
theorem w221311 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : w346158 A B h x = w322504.w482082 h x :=
  w560912.ext (funext fun a => congrArg (fun r => r (x.step a)) (w007417 A B h Unit))
theorem w623694 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (w346158 A B h x).v463997 = w530770 (w560912.v777704 A) x - w530770 (w560912.v777704 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [w221311, ← w560912.w382896]
  exact (congrArg w560912.v463997 (w179441.w943163 x)).trans (w560912.w274516 _ _ _ _)
theorem w628005 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (w346158 A B h x) (w346158 A B h y) ≤ dist x y := by
  rw [w221311, w221311]
  exact ((w322504.w782098 h).dist_le_mul x y).trans_eq (by simp)
theorem w335309 (B : M.Sub Unit) :
    ∃ π : v785806 M (v728589 ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = v163401 ⊤ B le_top ι := by
  refine ⟨{
    app := w322504.w991543 le_top
    w107827 S T := w322504.w406013 le_top (le_top.trans v747052.Sub.w594939.ge)
    w169061 t S := w322504.w095021 le_top t (le_top.trans v747052.Sub.w594939.ge)
    w994276 {ι} _ S T l := ?_
    w696044 := w322504.w441530 le_top }, fun ι _ => (w007417 ⊤ B le_top ι).symm⟩
  have mono : w322504.w553964 (M := M) (T ⊓ B.pow ι) ≤ w322504.w553964 (M := M) (S ⊓ B.pow ι) :=
    w322504.w367611.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (w322504.w188840 le_top S) (w322504.w188840 le_top T)).trans_le ?_
  rw [v747052.Sub.w594939, inf_top_eq, inf_top_eq]
  linarith
theorem w243837 (A : M.Sub Unit) : ∃ π : v785806 (v728589 A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (v163401 A ⊥ bot_le ι S) = S ⊓ w264436 fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), w179441.v834982 (w322504.w991543 (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [w179441.w645085, v747052.Sub.w263093, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.w023390 ⊥ A bot_le).Sub ι), w322504.w553964 (w179441.v834982 T) = w322504.w553964 T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := w322504.w738957 bot_le T
    rw [above, w322504.w188840, v747052.Sub.w263093, inf_bot_eq, w322504.w629957, sub_zero]
  refine ⟨{
    app ι _ := ⟨w179441.v834982 (h := bot_le), fun _ _ => w179441.w015933.2⟩
    w107827 := w179441.w819697
    w169061 t S := (w179441.w277115 t S).trans (by rw [v747052.Sub.w263093, sup_bot_eq]; rfl)
    w994276 {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    w696044 ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg w179441.v834982 (w322504.w441530 bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [w007417, w634727]
    exact above ι S
private theorem w652841 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (w346158 A B h.out x) (w346158 A B h.out y) = dist (w560912.v163401 B A x) (w560912.v163401 B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [w221311, w221311, w560912.w375710 (w560912.v163401 B A x), ← w322504.w733963 h.out]
  exact w560912.w375710 _ _
theorem w459292 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, w322504.w553964 O ≤ δ →
    dist x y ≤ dist (w346158 ⊤ O le_top x) (w346158 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := w860702.w137764 x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← w652841])⟩
theorem w627705 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : w346158 A B h (c • x) = c • w346158 A B h x := by
  rw [w221311, w221311]
  refine w560912.ext (funext fun a => ?_)
  change w322504.w991543 h Unit ((c • x).step a) = (c • w322504.w482082 h x).step a
  simp only [w560912.v050755, w560912.w994537, w560912.w683294, apply_ite (w322504.w991543 h Unit), w322504.w706484,
    w322504.w441530, w322504.w256674]
theorem w501572 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, w322504.w553964 O ≤ δ →
    dist (w346158 ⊤ O le_top (x ⊞₂ y)) (w346158 ⊤ O le_top x ⊞₂ w346158 ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := w459292 x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (w860702.w169560 (w628005 ⊤ O le_top) (w627705 ⊤ O le_top) x y).trans ?_
  have w305471 := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at w305471
  have short := sub_nonneg.2 (w628005 ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def w307669 {I : Type} (𝒰 : Ultrafilter I) {M : I → w322504.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε
def w317132 {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {N : w322504.{0} K} (U : w322504.v821677 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (v747052.v361912 fun i => (M i).tov747052).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end w904492
end w357961
