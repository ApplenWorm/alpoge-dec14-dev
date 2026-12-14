import Mathlib
import P.M83901
import P.M51130
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w498153

open Metric Topology Filter
open scoped MatrixGroups

theorem w330723 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have w588651 := congrArg Complex.im h
  have w795422 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at w588651 w795422
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 w588651 with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at w795422
  have hd : g 1 1 = 0 := by exact_mod_cast w795422
  have w557112 := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at w557112
  simp at w557112

theorem w027130 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) : w091073 g z ∈ v017302 := by
  have h : w091073 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    w099071.I.w523531 g ⟨z, hz⟩
  show 0 < (w091073 g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem w434061 (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ v017302) (hw : w ∈ v017302) (h : w091073 g z = w091073 g w) :
    z = w := by
  have h1 : w091073 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    w099071.I.w523531 g ⟨z, hz⟩
  have h2 : w091073 g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    w099071.I.w523531 g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem w979451 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) : DifferentiableAt ℂ (w091073 g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (w330723 g hz)

theorem w893910 {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ w449642 n) :
    v089970 γ z ∈ w449642 n :=
  Set.mem_univ_pi.2 fun k => w027130 (γ k) (Set.mem_univ_pi.1 hz k)

theorem w356163 {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (v089970 γ) (w449642 n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (w979451 (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem w569377 : Differentiable ℂ w221971 := fun u => by unfold w221971; fun_prop

theorem w088537 {n : ℕ} (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (w221971 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (w099071.P.w171634.w657218 hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (w221971 u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (w569377 u))

theorem w034104 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) :
    DifferentiableAt ℂ (w040099 γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (w979451 (γ k) (w099071.P.w171634.w857373 P hu k)).comp u (w088537 P hu k)

theorem w231901 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) :
    w040099 γ P u ∈ w449642 n :=
  Set.mem_univ_pi.2 fun k => w027130 (γ k) (w099071.P.w171634.w857373 P hu k)

theorem w140114 {n : ℕ} {C : w569116 n} {α : ℂ → Fin n → ℂ} (hα : w650034 C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (w449642 n)) :
    DifferentiableOn ℂ (fun u => F (α u)) v017302 := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (w034104 γ P hu).differentiableWithinAt)
    (fun u hu => w231901 γ P hu)

theorem w108297 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f v017302) {T : Set ℂ}
    (hT : T ⊆ v017302) (w236722 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ v017302, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ v017302 ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact w236722 ((w099071.A.w567072.w606484 f hf p hp hfp).mono hsub)

theorem w193854 {n : ℕ} {C : w569116 n} {α α' : ℂ → Fin n → ℂ} (hα' : w650034 C α')
    (hI : ¬ (α '' v017302 ∩ α' '' v017302).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (w449642 n)) (h : ∀ u ∈ v017302, F (α u) = 0) :
    ∀ u ∈ v017302, F (α' u) = 0 := by
  refine w108297 (w140114 hα' hF) (T := {u | u ∈ v017302 ∧ α' u ∈ α '' v017302})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, w573381, w483633⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, w573381, w483633⟩, rfl⟩
  · rintro u ⟨_, v, w573381, hvu⟩
    rw [← hvu]
    exact h v w573381

theorem w295854 {n : ℕ} {C : w569116 n} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ v017302 ∧ w040099 γ P u i = z}.Countable := by
  by_cases w713276 : {u | u ∈ v017302 ∧ w040099 γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 w713276]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := w713276
  have hex : ∃ p ∈ v017302, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (w099071.A.w567072.w606484 (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((w088537 P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, w769121⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact w434061 (γ i) (w099071.P.w171634.w857373 P hu i)
      (w099071.P.w171634.w857373 P hu0 i) (w769121.trans hz.symm)

theorem w128342 {n : ℕ} {C : w569116 n} {α : ℂ → Fin n → ℂ} (hα : w650034 C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ v017302 ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ v017302 ∧ w040099 γ P u = z} ⊆ {u | u ∈ v017302 ∧ w040099 γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (w295854 γ P hP hi (z i)).mono hsub

theorem w264057 (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    w091073 (g * ModularGroup.T ^ m) z = w091073 g (z + m) := by
  simp only [w091073, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem w456877 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) (u : ℂ) :
    w040099 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = w040099 γ P (u + 1) := by
  funext k
  show w091073 (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = w091073 (γ k) (P.β (u + 1) k)
  rw [w264057, w558414.w158440]
  push_cast
  rfl

end w099071.I.w498153

namespace w099071.I

open w099071.I.w498153

theorem w882337 : w102945 := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' v017302 ∩ α '' v017302).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (w449642 n) →
      ((∀ u ∈ v017302, F (α u) = 0) ↔ ∀ u ∈ v017302, F (α' u) = 0) :=
    fun F hF => ⟨w193854 hα' hI F hF, w193854 hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem w388163 : w375763 := fun _ _ _ hα hS z => w128342 hα hS z

theorem w719572 : w974180 := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO w816570
  have hT : ∀ m ∈ {m : ι | ¬ w767388 α0 (A m)}, {u | u ∈ v017302 ∧ α u ∈ A m '' v017302}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (w882337 n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => w128342 hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have w292249 : (⋃ z ∈ W, {u | u ∈ v017302 ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => w128342 hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ w767388 α0 (A m)}, {u | u ∈ v017302 ∧ α u ∈ A m '' v017302}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (w292249.union hBc).mono ?_
  rintro u ⟨w204069, hu⟩
  by_cases w738766 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion w738766 ⟨hO w204069, rfl⟩)
  · have w373821 : ¬ w767388 α0 (A (pick u)) := hu.resolve_left w738766
    obtain ⟨v, w573381, hvu⟩ := w816570 u w204069 w738766
    exact Or.inr (Set.mem_biUnion (x := pick u) w373821 ⟨hO w204069, v, w573381, hvu⟩)

theorem w224972 : w837648 := by
  intro n α0 γ α hα w695666 α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (v089970 γ z)) (w449642 n) :=
    hF.comp (w356163 γ) (fun z hz => w893910 γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (w695666 F hF)

theorem w527811 : w432922 := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ v017302 := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [w456877, sub_add_cancel] at this
  · intro h1 u hu
    rw [w456877]
    have hu' : u + 1 ∈ v017302 := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end w099071.I
