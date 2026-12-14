module

public import P.M48645
public import P.M60539
public import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v048871 {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact w942522.trans (by simp)

theorem v818941 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    v747052.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (v144200 t)

theorem w260732 {A B : M.Sub ι} (h : A ≤ B) (h' : w553964 B ≤ w553964 A) : A = B :=
  w919496.w088851 (L := M.Sub ι) h h'

theorem v047842 (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact v041526.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (w228837 s t x).symm⟩

theorem v138734 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (v047842 _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem w669972 {t : Matrix κ ι K} (ht : v663963 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    w553964 (M := M) (A.map t) = w553964 A := by
  rw [w361357 t A, ht, inf_bot_eq, w629957, add_zero]

theorem w489767 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : v663963 t (⊥ : M.Sub ι) = ⊥ :=
  v751309 (Matrix.nonsing_inv_mul t ht.isUnit)

theorem w239749 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).v663963 t = A := by
  rw [v466605, w489767 ht, sup_bot_eq]

theorem w081187 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.v663963 t = A.map t⁻¹ :=
  (w922803 (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem w428160 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.v663963 t).map t = A := by
  rw [w081187 ht, v708928, Matrix.mul_nonsing_inv t ht.isUnit, v747052.Sub.v117787]

theorem w125694 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : v663963 t (⊥ : M.Sub κ) = ⊥) (w513829 : v663963 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    w553964 B = w553964 (M := M) (B.map J) + w553964 (M := M) (B.v663963 t) := by
  rw [w361357 J B, w513829, inf_comm, ← v116500, w669972 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def w498900 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).v663963 (w996693 K (f j))

theorem w410740 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (w498900 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [w498900, v048871, w336600]

theorem w325324 (A B : ∀ j, M.Sub (τ j)) :
    w498900 f A ⊓ w498900 f B = w498900 f fun j => A j ⊓ B j :=
  w998530 fun x => by simp only [v695908, w410740, forall_and]

theorem w412472 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ w498900 f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (w410740 f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem w242348 (t : Matrix κ ι K) (x : ι → M.W) :
    v089970 M.W t x = ∑ j, v089970 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, w830422, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem w847935 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (w498900 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w242348 hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (w410740 f).1 hx j, rfl⟩

open Classical in
private theorem w643630 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    w553964 (w498900 f fun i => if i ∈ insert j s then A i else ⊥) =
      w553964 (A j) + w553964 (w498900 f fun i => if i ∈ s then A i else ⊥) := by
  rw [w361357 (w996693 K (f j))]
  congr 2
  · refine le_antisymm (w122697.2 fun x hx => w336600.2 ?_) fun y hy => ?_
    · simpa using (w410740 f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine w708436.2 ⟨x, (w410740 f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine w998530 fun x => ?_
    simp only [v695908, w410740, w336600]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem w664505 (A : ∀ j, M.Sub (τ j)) : w553964 (w498900 f A) = ∑ j, w553964 (A j) := by
  classical
  have h : ∀ s : Finset J, w553964 (w498900 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, w553964 (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (w498900 f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => v860310.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (v860310.1 ((w410740 f).1 hx p.1)) p.2
      simp [this, w629957]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert w643630 hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A)
include hφ

theorem w524309 (A : M.Sub ι) : w553964 (M := N) (φ.app ι A) = w553964 A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → w553964 (M := N) (φ.app ι A) = w553964 A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => v860310.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.w696044, w629957, w629957]
    | insert j s _ ih =>
      intro A hA
      rw [w361357 (w996693 K fun _ : Unit => j) A, w361357 (w996693 K fun _ : Unit => j) (φ.app ι A), ← φ.w169061, hφ,
        ← ih (A ⊓ _), φ.w102243, φ.w884161, φ.w696044]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (v860310.1 (w336600.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem w962411 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := w694147.w285800 (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [w230914, w524309 φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end w042289
end w904492
end w357961
