import Mathlib
import P.M36236

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w766571

open Metric Set Module Filter Topology w273655

theorem w132791 {X ι : Type} {C : w151962 X} {d : ℕ} (s : Finset ι) {f : ι → X → ℝ}
    (h : ∀ i, w704041 C d (f i)) : w704041 C d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 0))
  | insert a s ha ih => exact .congr (fun x _ => by rw [Finset.sum_insert ha]) (.add (h a) ih)

theorem w938940 {X : Type} {C : w151962 X} {d : ℕ} {f : X → ℝ} (h : w704041 C d f) (c : ℝ) :
    w704041 C d (fun x => c * f x) := .mono (by omega) (.mul (.const c) h)

theorem w773982 {X : Type} {C : w151962 X} {d n : ℕ} (A : X → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, w704041 C d (fun x => A x i j)) : w704041 C (n * d) (fun x => (A x).det) :=
  .congr (fun x _ => Matrix.det_apply' (A x))
    (w132791 Finset.univ fun σ : Equiv.Perm (Fin n) => w938940 (w368140 fun i => h (σ i) i) _)

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem w392932 {C : w151962 X} (hC : v374654 C) {d : ℕ} {f : X → ℝ} (h : w704041 C d f) :
    ContDiffOn ℝ 1 f C.U := by
  induction h with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | mono _ _ h1 => exact h1
  | congr he _ h1 => exact h1.congr he

theorem w577280 {C : w151962 X} (hC : v374654 C) {d : ℕ} {f : X → ℝ} (h : w704041 C d f) {x : X}
    (hx : x ∈ C.U) : DifferentiableAt ℝ f x :=
  ((w392932 hC h).differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hx)

noncomputable def co [FiniteDimensional ℝ V] {ι : Type} (B : Basis ι ℝ V) (i : ι) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (B.coord i)

theorem w955636 [FiniteDimensional ℝ V] {ι : Type} (B : Basis ι ℝ V) (i : ι) (v : V) :
    co B i v = B.repr v i := rfl

theorem w653308 [FiniteDimensional ℝ V] {C : w151962 X} (hC : v374654 C) {d : ℕ} {F : X → V}
    (h : w858669 C d F) : ContDiffOn ℝ 1 F C.U := by
  let B := Module.finBasis ℝ V
  have : F = fun x => ∑ i, co B i (F x) • B i := by
    funext x; exact (B.sum_repr (F x)).symm
  rw [this]
  exact ContDiffOn.sum fun i _ => (w392932 hC (h (co B i))).smul contDiffOn_const

theorem w114793 {C : w151962 X} {α : ℕ} {ξ : X → X →L[ℝ] X} (hC : w759782 C α ξ) {d : ℕ} {f : X → ℝ}
    (h : w704041 C d f) (e : X) : w704041 C (d + α) (fun x => fderiv ℝ f x (ξ x e)) := by
  induction h with
  | const c => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 0))
  | gen hg => exact .mono (by omega) (hC.frame _ hg e)
  | add hf hg h1 h2 =>
    refine .congr (fun x hx => ?_) (.add h1 h2)
    rw [fderiv_fun_add (w577280 hC.smooth hf hx) (w577280 hC.smooth hg hx)]; rfl
  | mul hf hg h1 h2 =>
    refine .congr (fun x hx => ?_) (.add (.mono (by omega) (.mul hf h2)) (.mono (by omega) (.mul hg h1)))
    rw [fderiv_fun_mul (w577280 hC.smooth hf hx) (w577280 hC.smooth hg hx)]; rfl
  | mono hle _ h1 => exact .mono (by omega) h1
  | congr he _ h1 =>
    refine .congr (fun x hx => ?_) h1
    rw [Filter.EventuallyEq.fderiv_eq (mem_of_superset (hC.smooth.1.mem_nhds hx) he)]

theorem w488338 {n : ℕ} {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (B : Basis (Fin n) ℝ E) (B' : Basis (Fin n) ℝ F) (f : E →ₗ[ℝ] F) :
    (LinearMap.toMatrix B B' f).det ≠ 0 ↔ Function.Bijective f := by
  constructor
  · intro h
    have := (LinearEquiv.ofIsUnitDet (f := f) (v := B) (v' := B') (isUnit_iff_ne_zero.2 h)).bijective
    have e : ⇑(LinearEquiv.ofIsUnitDet (f := f) (v := B) (v' := B') (isUnit_iff_ne_zero.2 h)) = f := by
      funext x; simp
    rwa [e] at this
  · intro h
    exact isUnit_iff_ne_zero.1 (LinearEquiv.isUnit_det (LinearEquiv.ofBijective f h) B B')

theorem v111333 [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] {C : w151962 X} {d : ℕ} (L : X → X →L[ℝ] V)
    (hL : ∀ e, w858669 C d (fun x => L x e)) (hdim : finrank ℝ V + 1 = finrank ℝ X) :
    ∃ t : X → X, w858669 C (finrank ℝ X * d) t ∧
      ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0) := by
  classical
  set m := finrank ℝ V with hm
  let B : Basis (Fin (m + 1)) ℝ X := Module.finBasisOfFinrankEq ℝ X hdim.symm
  let B' : Basis (Fin m) ℝ V := Module.finBasisOfFinrankEq ℝ V rfl
  let f : X → (X →ₗ[ℝ] ℝ) → X →ₗ[ℝ] (Fin (m + 1) → ℝ) := fun x l =>
    LinearMap.pi (Fin.cons l fun i => (B'.coord i).comp (L x).toLinearMap)
  let A : X → (X →ₗ[ℝ] ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun x l =>
    LinearMap.toMatrix B (Pi.basisFun ℝ _) (f x l)
  have w671926 : ∀ x l j, A x l 0 j = l (B j) := fun x l j => by
    simp [A, f, LinearMap.toMatrix_apply]
  have hAs : ∀ x l i j, A x l (Fin.succ i) j = co B' i (L x (B j)) := fun x l i j => by
    simp [A, f, LinearMap.toMatrix_apply, w955636]
  let m768693 : X → Fin (m + 1) → ℝ := fun x j =>
    (-1) ^ (j : ℕ) * (Matrix.of fun i k => co B' i (L x (B (j.succAbove k)))).det
  let t : X → X := fun x => ∑ j, m768693 x j • B j
  have hlt : ∀ x (l : X →ₗ[ℝ] ℝ), l (t x) = (A x l).det := by
    intro x l
    rw [Matrix.det_succ_row_zero]
    simp only [t, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (A x l).submatrix Fin.succ j.succAbove =
        Matrix.of fun i k => co B' i (L x (B (j.succAbove k))) := by
      ext i k; exact hAs x l i _
    rw [this, w671926]; simp only [m768693]; ring
  refine ⟨t, fun l => ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · refine .congr (g := fun x => l (t x)) (f := fun x => ∑ j, l (B j) * m768693 x j) (fun x _ => ?_)
      (w132791 _ fun j => w938940 (w938940 (.mono ?_ (w773982
        (fun x => Matrix.of fun i k => co B' i (L x (B (j.succAbove k))))
        fun i k => hL (B (j.succAbove k)) (co B' i))) ((-1) ^ (j : ℕ))) (l (B j)))
    · simp only [t, map_sum, map_smul, smul_eq_mul, mul_comm]
    · rw [← hdim]; nlinarith
  · refine B'.ext_elem fun i => ?_
    have := hlt x ((B'.coord i).comp (L x).toLinearMap)
    rw [Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
      (funext fun j => by rw [w671926, hAs]; rfl)] at this
    simpa using this
  · intro hs w846707
    have hk : finrank ℝ (LinearMap.ker (L x).toLinearMap) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (L x).toLinearMap
      rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
      omega
    obtain ⟨k, w532320, w578897⟩ := finrank_eq_one_iff'.1 hk
    obtain ⟨j, hj⟩ : ∃ j, B.repr k.1 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact w532320 (Subtype.ext (B.ext_elem fun i => by simpa using hc i))
    have hinj : Function.Injective (f x (B.coord j)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have w579332 : z ∈ LinearMap.ker (L x).toLinearMap := by
        rw [LinearMap.mem_ker]
        refine B'.ext_elem fun i => ?_
        simpa [f] using congrFun hz i.succ
      obtain ⟨c, hc⟩ := w578897 ⟨z, w579332⟩
      have hz' : z = c • k.1 := (congrArg Subtype.val hc).symm
      have h0 : B.repr z j = 0 := by simpa [f] using congrFun hz 0
      rw [hz', map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      rw [hz', (mul_eq_zero.1 h0).resolve_right hj, zero_smul]
    have := (w488338 B (Pi.basisFun ℝ _) _).2 ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [← hdim])).1 hinj⟩
    exact this ((hlt x _).symm.trans (by rw [w846707, map_zero]))
  · intro w846707 v
    obtain ⟨j, hj⟩ : ∃ j, B.repr (t x) j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact w846707 (B.ext_elem fun i => by simpa using hc i)
    have hb := (w488338 B (Pi.basisFun ℝ _) (f x (B.coord j))).1 (by
      have := hlt x (B.coord j); exact this ▸ hj)
    obtain ⟨z, hz⟩ := hb.2 (Fin.cons 0 fun i => B'.repr v i)
    exact ⟨z, B'.ext_elem fun i => by simpa [f] using congrFun hz i.succ⟩

theorem w141333 {X : Type} {C : w151962 X} (d : ℕ) (f : X → ℂ) :
    w858669 C d f ↔ w704041 C d (fun x => (f x).re) ∧ w704041 C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine .congr (fun x _ => ?_) (.add (w938940 h.1 (l 1)) (w938940 h.2 (l Complex.I)))
  have : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

end w160848.K.w766571

namespace w160848.K

open Module w273655 w766571

theorem w182767 : v575289 := by
  intro X _ _ _ C
  refine ⟨fun hC V _ _ _ d F h => w653308 hC h, fun α ξ d f hC h e => w114793 hC h e,
    fun V _ _ _ d L hL => ⟨fun hdim => ?_, v111333 L hL⟩, w141333, fun d f => ⟨fun h => h (.id ℝ ℝ),
      fun h l => ?_⟩, fun V _ _ d e L t hL ht l => ?_, fun d e f g hf hg => ?_⟩
  · let B := Module.finBasisOfFinrankEq ℝ X rfl
    let B' := Module.finBasisOfFinrankEq ℝ V hdim
    refine ⟨fun x => (LinearMap.toMatrix B B' (L x).toLinearMap).det, w773982 _ fun i j => ?_,
      fun x => w488338 B B' _⟩
    exact .congr (fun x _ => by rw [LinearMap.toMatrix_apply]; rfl) (hL (B j) (co B' i))
  · refine .congr (fun x _ => ?_) (w938940 h (l 1))
    have : l (f x) = l (f x • (1 : ℝ)) := by simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  · let B := Module.finBasis ℝ X
    refine .congr (fun x _ => ?_) (w132791 Finset.univ fun i => .mul (hL (B i) l) (ht (co B i)))
    show l (L x (t x)) = _
    conv_lhs => rw [← B.sum_repr (t x)]
    simp only [map_sum, map_smul, smul_eq_mul, w955636, mul_comm]
  · obtain ⟨f1, f2⟩ := (w141333 d f).1 hf
    obtain ⟨g1, g2⟩ := (w141333 e g).1 hg
    exact (w141333 _ _).2 ⟨.congr (fun x _ => by rw [Complex.mul_re]; ring)
      (w325739 (.mul f1 g1) (.mul f2 g2) (-1)),
      .congr (fun x _ => by rw [Complex.mul_im]) (.add (.mul f1 g2) (.mul f2 g1))⟩

end w160848.K
