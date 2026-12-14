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
  v747052.Sub.w122697.1 ((π.w169061 t _).symm.trans_le ((π.app κ).mono (v747052.Sub.v142627 t B)))
private theorem v785806.w962411 (π : v785806 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.w696044]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.w107827, ih]
private theorem v785806.w512915 (π : v785806 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (w264436 A) ≤ w264436 A' := by
  unfold w264436
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.w827946 _ _).trans (v747052.Sub.v698166 _ (h j)))
private theorem v785806.w968840 (π : v785806 M N) {k : ℕ} {D : v999155 M k} {D' : v999155 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.w977455 e e') ≤ D'.w977455 e e' := by
  have hl : D'.w524508 = D.w524508 := by simp only [v999155.w524508, hg, hR]
  have w181890 : D'.w492462 = D.w492462 := by simp only [v999155.w492462, hR]
  unfold v999155.w977455
  rw [hl, w181890]
  refine (π.w827946 _ _).trans (v747052.Sub.v698166 _ ?_)
  unfold v999155.w643321
  rw [π.w962411]
  refine iSup_mono fun i => ?_
  rw [π.w169061]
  refine v747052.Sub.v146988 _ ?_
  unfold v999155.w915440
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.w169061, hg, hR]
  exact v747052.Sub.v146988 _ (π.w512915 fun j => hz v _)
private theorem w447613 [Infinite K] {k : ℕ} (D : v999155 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : v999155 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.v565840.v892529 p = D.v565840.v892529 p := by
  have hi : ∀ v, w327685 (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.w560302, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := w519466 D ⟨D.g, D.det, D.w560302, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => w560912.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact w560912.ext (funext fun a => by simp)
theorem v785806.w907076 [Infinite K] (π : v785806 M N) {k : ℕ} (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.v565840.v892529 p).step a) ≤ (D'.v565840.v892529 p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := w447613 D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := w447613 D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.v498322 a = D₁.v498322 a := by simp only [v999155.v498322, v999155.w492462, R₁, R₂]
  rw [← f₁, ← f₂, v999155.w567093, v999155.w567093, v999155.w515711 _ _ hp, v999155.w515711 _ _ hp, hi,
    π.w169061]
  exact v747052.Sub.v146988 _ (π.w968840 (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem w634727 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (w264436 fun _ : ι => A) = A.pow ι :=
  v747052.Sub.ext fun x => (w380618 _ x).trans v747052.Sub.v998217.symm

abbrev v728589 (A B : M.Sub Unit) (h : B ≤ A) : w322504.{0} K := M.tow961244.v728589 A B h (w322504.w306537 _ _)
private theorem w155391 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ v747052.w542747 A B (w322504.w991543 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ w264436 fun _ => A) ⊔ w264436 fun _ => B).1 := by
  rw [w634727, w634727]
  exact (congrArg (x ∈ ·.1) (w179441.w139986 h S)).to_iff.trans w179441.w744000
theorem w242266 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (v728589 A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ v747052.w542747 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ w264436 fun _ => A) ⊔ w264436 fun _ => B).1 :=
  ⟨fun ι _ => w322504.w991543 h ι, fun _ _ S x => w155391 h S x⟩
def v163401 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (v728589 A B h).Sub ι :=
  (w242266 A B h).choose ι
theorem w007417 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : v163401 A B h ι = w322504.w991543 h ι :=
  OrderHom.ext _ _ <| funext fun S => w961244.v503235 <| v747052.Sub.ext fun x =>
    ((w242266 A B h).choose_spec ι S x).trans (w155391 h S x).symm
theorem w785871 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : w322504.w553964 (v163401 A B h ι S) =
    w322504.w553964 (M := M) (S ⊓ w264436 fun _ => A) - w322504.w553964 (M := M) (S ⊓ w264436 fun _ => B) := by
  rw [w007417]
  exact (w322504.w188840 h S).trans (by rw [w634727, w634727])
theorem w318696 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (v163401 A B h ι) :=
  w007417 A B h ι ▸ w322504.w738957 h
theorem w179627 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : w023178 fun a => v163401 A B h Unit (x.step a) := by
  rw [w007417]
  exact (w322504.w482082 h x).w567275
def w346158 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (v728589 A B h).F := (w179627 A B h x).w392085
theorem w221311 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : w346158 A B h x = w322504.w482082 h x :=
  w560912.ext (funext fun a => by rw [w346158, w023178.w120855, w007417]; rfl)
theorem w623694 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (w346158 A B h x).v463997 = w530770 (w560912.v777704 A) x - w530770 (w560912.v777704 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [w221311]
  exact (congrArg w560912.v463997 (w179441.w943163 x)).trans
    ((w560912.w274516 _ _ _ _).trans (w560912.w382896 B A x))
private theorem w652841 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (w346158 A B h.out x) (w346158 A B h.out y) = dist (w560912.v163401 B A x) (w560912.v163401 B A y) := by
  rw [w221311, w221311]
  exact (congrArg₂ dist (w179441.w943163 x) (w179441.w943163 y)).trans
    (w560912.w269363 _ _ _ (w179441.w615899 h.out).map_inf _ _)
theorem w628005 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (w346158 A B h x) (w346158 A B h y) ≤ dist x y := by
  rw [w221311, w221311]
  exact ((w322504.w782098 h).dist_le_mul x y).trans_eq (by simp)
theorem w335309 (B : M.Sub Unit) :
    ∃ π : v785806 M (v728589 ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = v163401 ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ v747052.Sub.pow ι ⊤ := fun S => by
    rw [v747052.Sub.w594939]
    exact le_top
  refine ⟨⟨fun ι _ => v163401 ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [w007417]
    exact w322504.w406013 _ (top T)
  · simp only [w007417]
    exact w322504.w095021 _ t (top S)
  · simp only [w785871, w634727, v747052.Sub.w594939, inf_top_eq]
    linarith [w322504.w168669 (inf_le_inf_right (v747052.Sub.pow ι B) hST)]
  · simp only [w007417]
    exact w322504.w441530 _ ι
theorem w243837 (A : M.Sub Unit) : ∃ π : v785806 (v728589 A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (v163401 A ⊥ bot_le ι S) = S ⊓ w264436 fun _ => A := by
  have w718873 : ∀ {ι : Type} [Fintype ι] (T : (v728589 A ⊥ bot_le).Sub ι),
      w322504.w553964 (w179441.v834982 (h := bot_le) T) = w322504.w553964 T := fun T => by
    conv_rhs => rw [← w179441.w569754 T]
    refine Eq.symm ((w322504.w188840 _ _).trans ?_)
    rw [v747052.Sub.w263093, inf_bot_eq, w322504.w629957, sub_zero, inf_eq_left.2 (w179441.w462574 T)]
  refine ⟨⟨fun ι _ => ⟨w179441.v834982 (h := bot_le), fun _ _ => w179441.w015933.2⟩,
    fun S T => w179441.w819697 S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (w179441.w277115 t S).trans (by rw [v747052.Sub.w263093, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (w718873 _) (w718873 _)).le
  · have e := w179441.w645085 (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [w322504.w441530, bot_inf_eq, v747052.Sub.w263093, sup_bot_eq] at e
  · rw [w007417]
    exact (w179441.w645085 _).trans (by rw [v747052.Sub.w263093, sup_bot_eq, w634727])
theorem w459292 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, w322504.w553964 O ≤ δ →
    dist x y ≤ dist (w346158 ⊤ O le_top x) (w346158 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := w860702.w137764 x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [w652841]
  exact h O ((w322504.w230914 O).trans_le hO)
theorem w627705 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : w346158 A B h (c • x) = c • w346158 A B h x :=
  w560912.ext <| funext fun a => by
    simp only [w346158, w023178.w120855, w560912.v050755, w560912.w994537]
    split_ifs
    · simp only [w560912.w683294]
      split_ifs <;> simp only [w007417] <;>
        first | exact w322504.w706484 h Unit | exact w322504.w441530 h Unit
    · rfl
theorem w501572 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, w322504.w553964 O ≤ δ →
    dist (w346158 ⊤ O le_top (x ⊞₂ y)) (w346158 ⊤ O le_top x ⊞₂ w346158 ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := w459292 x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := w860702.w169560 (w628005 ⊤ O le_top) (w627705 ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := w628005 ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (w346158 ⊤ O le_top x) (w346158 ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def w307669 {I : Type} (𝒰 : Ultrafilter I) {M : I → w322504.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε
def w317132 {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {N : w322504.{0} K} (U : w322504.v821677 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (v747052.v361912 fun i => (M i).tov747052).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end w904492
end w357961
