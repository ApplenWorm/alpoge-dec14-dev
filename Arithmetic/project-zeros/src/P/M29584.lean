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
  rw [← Finset.inf_univ_eq_iInf, w942522]; simp

theorem v818941 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    v747052.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := w322504.v818941 t A

theorem w260732 {A B : M.Sub ι} (h : A ≤ B) (h' : w553964 B ≤ w553964 A) : A = B := w481802 h h'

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
    exact (v047842 _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem w669972 {t : Matrix κ ι K} (ht : v663963 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    w553964 (M := M) (A.map t) = w553964 A := by
  rw [eq_comm, w361357 t A, ht, inf_bot_eq, w629957, add_zero]

theorem w489767 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : v663963 t (⊥ : M.Sub ι) = ⊥ :=
  v751309 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem w239749 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).v663963 t = A := by
  rw [v466605, w489767 ht, sup_bot_eq]

theorem w081187 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.v663963 t = A.map t⁻¹ :=
  (w922803 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem w428160 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.v663963 t).map t = A := by
  rw [v116500, v554012 (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem w125694 {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : v663963 t (⊥ : M.Sub κ) = ⊥) (w513829 : v663963 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    w553964 B = w553964 (M := M) (B.map J) + w553964 (M := M) (B.v663963 t) := by
  rw [w361357 J B, w513829, inf_comm, ← v116500, w669972 ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def w498900 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).v663963 (w996693 K (f j))

theorem w410740 {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (w498900 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  v048871.trans (forall_congr' fun _ => w336600)

theorem w325324 (A B : ∀ j, M.Sub (τ j)) :
    w498900 f A ⊓ w498900 f B = w498900 f fun j => A j ⊓ B j :=
  w998530 fun x => by simp only [v695908, w410740, forall_and]

theorem w412472 {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ w498900 f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w410740 _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [w830422]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem w242348 (t : Matrix κ ι K) (x : ι → M.W) :
    v089970 M.W t x = ∑ j, v089970 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [w830422, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem w847935 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (w498900 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w242348 hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (w410740 _).1 hx j, rfl⟩

open Classical in
private theorem w643630 (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    w553964 (w498900 f fun i => if i ∈ insert j s then A i else ⊥) =
      w553964 (A j) + w553964 (w498900 f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have w118672 : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have w588651 : (w498900 f fun i => if i ∈ insert j s then A i else ⊥).map (w996693 K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [w491894]; simpa using (w410740 _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine w708436.2 ⟨x, (w410740 _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have w441061 : (w498900 f fun i => if i ∈ insert j s then A i else ⊥) ⊓ v663963 (w996693 K (f j)) ⊥ =
      w498900 f fun i => if i ∈ s then A i else ⊥ := by
    refine w998530 fun x => ?_
    simp only [v695908, w410740, w336600, v860310]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact w118672 i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (w118672 i hij).symm ▸ h i
  rw [w361357 (w996693 K (f j)), w588651, w441061]

theorem w664505 (A : ∀ j, M.Sub (τ j)) : w553964 (w498900 f A) = ∑ j, w553964 (A j) := by
  classical
  have key : ∀ s : Finset J, w553964 (w498900 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, w553964 (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (w498900 f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => v860310.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((w410740 _).1 hx a) k
      rw [h0, w629957, Finset.sum_empty]
    | insert j s hj ih => rw [w643630 hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A)
include hφ

theorem w524309 (A : M.Sub ι) : w553964 (M := N) (φ.app ι A) = w553964 A := by
  classical
  obtain ⟨Z, w512847⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => v663963 (w996693 K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, w553964 (M := N) (φ.app ι (A ⊓ Z s)) = w553964 (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [w512847, Finset.sdiff_empty]
        exact bot_unique fun x hx => v860310.2 <| funext fun k =>
          congrFun (v860310.1 (w336600.1 (w942522.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.w696044, w629957, w629957]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ v663963 (w996693 K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [w512847 s, hs, Finset.inf_insert, ← w512847, inf_comm (v663963 _ _) (Z _), inf_assoc]
      calc w553964 (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = w553964 (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (w996693 K fun _ : Unit => i))) +
              w553964 (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ v663963 (w996693 K fun _ : Unit => i) ⊥)) := by
            rw [φ.w169061, φ.w102243 (A ⊓ Z (insert i s)), φ.w884161, φ.w696044]; exact w361357 _ _
        _ = w553964 (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← w361357]
  simpa [w512847] using key Finset.univ

theorem w962411 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  w322504.w289513.w962411 (fun _ _ B => w524309 φ hφ B) A
end Hom

end w042289
end w904492
end w357961
