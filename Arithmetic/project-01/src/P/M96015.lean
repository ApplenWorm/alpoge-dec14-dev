import Mathlib
import P.M34023

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

namespace w675357

open MvPolynomial w920401 Filter Topology

noncomputable section

variable {ι : Type}

structure w265480 (V : ℕ → Submodule ℝ (w523590 ι)) : Prop where
  one : ∀ d, (1 : w523590 ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : w523590 ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (w523590 ι)}

theorem w265480.const (hV : w265480 V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def w359147 (V : ℕ → Submodule ℝ (w523590 ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem w359147.const (hV : w265480 V) (d : ℕ) (c : ℂ) : w359147 V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem w359147.mono (hV : w265480 V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : w359147 V d F) : w359147 V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem w359147.v887761 (hV : w265480 V) {d : ℕ} {f : w523590 ι} (hf : f ∈ V d) : w359147 V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem w359147.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : w359147 V d F) (hG : w359147 V d G) :
    w359147 V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem w359147.v121055 {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : w359147 V d F) (hG : w359147 V d G) :
    w359147 V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem w359147.mul (hV : w265480 V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : w359147 V d F) (hG : w359147 V e G) :
    w359147 V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem w359147.v078602 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, w359147 V d (F a)) :
    w359147 V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem w359147.v227210 (hV : w265480 V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, w359147 V (dg a) (F a)) : w359147 V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using w359147.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact w359147.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w359147.pow (hV : w265480 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : w359147 V d F) (m : ℕ) :
    w359147 V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using w359147.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact w359147.mul hV ih hF

theorem w359147.w142498 (hV : w265480 V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : w359147 V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem w359147.eval (hV : w265480 V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (w513829 : ∀ k, w359147 V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    w359147 V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine w359147.v078602 _ _ fun m hm => ?_
  have h1 : w359147 V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    w359147.mul hV (w359147.const hV 0 _) (w359147.v227210 hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => w359147.pow hV (w513829 i) (m i)))
  refine w359147.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def w955247 {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def w139606 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ w413139, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (w955247 a z e i)

theorem w911621 (hV : w265480 V) {n δ : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ w413139, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (w513829 : ∀ k, w359147 V 4 (fun x => J x k)) (w512847 : ∀ k, w359147 V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => w139606 w413139 a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ w413139, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (w359147.w142498 hV (w359147.eval hV J w513829 G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (w955247 a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, w359147 V 1 (fun x => (E x i r s : ℂ)) := fun r s => w359147.v887761 hV (hE i r s)
    have t1 : w359147 V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      w359147.mono hV (by norm_num) (w359147.add (w359147.mul hV (c 0 0) (w512847 (a i))) (w359147.mono hV (by norm_num) (c 0 1)))
    have t2 : w359147 V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      w359147.mul hV (w512847 i) (w359147.add (w359147.mul hV (c 1 0) (w512847 (a i))) (w359147.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (w359147.w142498 hV (w359147.v121055 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [w139606, Finset.sum_apply]


def w682469 (ι : Type) (d : ℕ) : Submodule ℝ (w523590 ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem w682469.w779923 : w265480 (w682469 ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem w408226 [Fintype ι] [DecidableEq ι] (L : List (w523590 ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.w779923 [Fintype ι] [DecidableEq ι] (al : w655437) (L : List (w523590 ι)) : w265480 (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : w523590 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem w284523 : ∀ k x : ℕ, w160848.w731930 k x = w920401.w731930 k x
  | 0, x => rfl
  | k + 1, x => by simp only [w160848.w731930, w920401.w731930, w284523 k x]

abbrev w529675 (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : w529675 n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : w529675 n := Sum.inr (i, 1)

def w156585 (n : ℕ) : Finset (w529675 n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def w476996 {n : ℕ} (x : w529675 n → ℝ) : Fin n → ℂ := fun i => w160848.K.w391663 c₁ c₂ x i

def w732858 {n : ℕ} (x : w529675 n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def w983202 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : w523590 (w529675 n) :=
  fun x => w139606 w413139 a (w211692.w289926 (w476996 x)) (w476996 x) (w732858 x)

def v749107 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : w529675 n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem w381196 (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem w864356 {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : w529675 n) ∈ w156585 n := by simp [w156585]

theorem w107767 {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : w529675 n) ∉ w156585 n := by simp [w156585]

theorem w971530 (n : ℕ) : (w156585 n).card = 4 * n := by
  rw [w156585, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem w924209 (n : ℕ) : Fintype.card (w529675 n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem w789435 {n : ℕ} {x y : w529675 n → ℝ} (h : ∀ i, i ∉ w156585 n → x i = y i) : w476996 x = w476996 y := by
  funext k
  simp only [w476996, w160848.K.w391663]
  rw [h (c₁ k) (w107767 (k, 0)), h (c₂ k) (w107767 (k, 1))]

theorem w309820 {n : ℕ} (x p : w529675 n → ℝ) : w476996 ((w156585 n).piecewise x p) = w476996 p :=
  w789435 fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem w970362 {n : ℕ} (x p : w529675 n → ℝ) : w732858 ((w156585 n).piecewise x p) = w732858 x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (w864356 _)

theorem w111125 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    w476996 (v749107 G w) = fun i => w160848.K.w407476 (w i).1 (w i).2 := by
  funext i
  simp [w476996, w160848.K.w391663, v749107, c₁, c₂]

theorem w074565 (w908106 : w160848.K.w314734) (t u : ℝ) : |(w160848.K.w407476 t u).re| < 1 ∧ 3 / 4 < (w160848.K.w407476 t u).im := by
  have h : w160848.K.w407476 t u ∈ Set.range (fun p : ℝ × ℝ => w160848.K.w407476 p.1 p.2) := ⟨(t, u), rfl⟩
  rw [w908106.2.2.2] at h
  exact h

theorem w513606 {w : ℂ} (hw : 0 < w.im) : w211692.w478872 w = w099071.w478872 w := by
  rw [w211692.w478872, dif_pos hw, w099071.w478872, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem w791373 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem w895438 (w908106 : w160848.K.w314734) {n : ℕ} {x y : w529675 n → ℝ} {i : w529675 n} (hi : i ∉ w156585 n) (h : x i ≠ y i) :
    w476996 x ≠ w476996 y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (w864356 e)
  · have hk := congrFun he k
    simp only [w476996, w160848.K.w391663] at hk
    have := @w908106.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem w727493 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    w139606 w413139 a j z e = 0 ↔ (∀ G ∈ w413139, MvPolynomial.eval j G = 0) ∧ ∀ i, w955247 a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ w413139, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (w955247 a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [w139606, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem w273909 (w391041 : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (w391041.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((w391041.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem w969336 (w391041 : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (w391041.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (w391041.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem w509681 {n : ℕ} (w908106 : w160848.K.w314734) (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (w145145 : Finset (Fin n)) (q : w529675 n → ℝ)
    (w557112 : ∀ i, 0 < w732858 q i 0 0 * w732858 q i 1 1 - w732858 q i 0 1 * w732858 q i 1 0)
    (w906346 : ∀ i ∈ w145145, w732858 q i 1 0 ≠ 0) (hw : ¬ w233083 (w983202 w413139 a) (w156585 n) q) : v757291 w413139 a w145145 (w476996 q) := by
  simp only [w233083, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have w000881 : ∀ᶠ x in 𝓝 q, ∀ i, 0 < w732858 x i 0 0 * w732858 x i 1 1 - w732858 x i 0 1 * w732858 x i 1 0 ∧
      (i ∈ w145145 → w732858 x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : w529675 n → ℝ => w732858 x i 0 0 * w732858 x i 1 1 - w732858 x i 0 1 * w732858 x i 1 0 := by
      simp only [w732858]; fun_prop
    have w009678 : Continuous fun x : w529675 n → ℝ => w732858 x i 1 0 := by
      simp only [w732858]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (w557112 i)).and ?_
    by_cases hi : i ∈ w145145
    · exact (w009678.continuousAt.eventually_ne (w906346 i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (w476996 : (w529675 n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := w908106.2.1
    have h2 : Continuous fun x : w529675 n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto w476996 (𝓝[{x | w476996 x ≠ w476996 q}] q) (𝓝[≠] w476996 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually w000881).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨w736210, w221876⟩ := (w727493 w413139 a _ _ _).mp hg0
  refine ⟨⟨fun G hG => w736210 G hG, fun i => Matrix.of fun r s => ((w732858 x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    w895438 w908106 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((w732858 x k r s : ℝ) : ℂ)).det =
        ((w732858 x k 0 0 * w732858 x k 1 1 - w732858 x k 0 1 * w732858 x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := w221876 k
    simp only [w955247, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (w864356 _)
    refine ⟨?_, ?_⟩
    · rw [w969336]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, w732858]
      rw [w273909, h2, Complex.ofReal_zero]

theorem w691774 (al : w920401.w655437) (w908106 : w160848.K.w314734) (w364621 : w549130) : w101355 := by
  intro n₀ h hh n hn δ w413139 a w145145 T w421579 w391614 hT w935674 hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := w908106.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have w194148 : 16 ≤ S := by omega
  have w507932 : Fintype.card (w529675 n) ≤ S := by rw [w924209]; omega
  obtain ⟨L, w112801, hL⟩ := hK (w529675 n) (Fin n) c₁ c₂ S (w381196 n) w194148 w507932
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ w421579 →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ w211692.w046545 w413139 a w145145 g z) := by
    intro z
    by_cases hz : z ∈ w421579
    · obtain ⟨g, hg⟩ := w935674 z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose w656176 hgm using hg
  have hc : ∀ w : ℂ, ∃ w753228 : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → w160848.K.w407476 w753228.1 w753228.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => w160848.K.w407476 p.1 p.2) := by rw [w908106.2.2.2]; exact hw
      obtain ⟨w753228, htu⟩ := hr
      exact ⟨w753228, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose w684624 hcz using hc
  have w808970 : ∀ z ∈ w421579, w476996 (v749107 (w656176 z) fun i => w684624 (z i)) = z := by
    intro z hz
    rw [w111125]
    funext i
    have hb := (hgm z hz).2.2 i
    have w279451 := w791373 hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) w279451.1 w279451.2
  set P : Finset (w529675 n → ℝ) := w421579.image fun z => v749107 (w656176 z) fun i => w684624 (z i) with w799076
  have hinj : Set.InjOn (fun z => v749107 (w656176 z) fun i => w684624 (z i)) w421579 := by
    intro z hz z' hz' he
    have := congrArg w476996 he
    simp only at this
    rw [w808970 z hz, w808970 z' hz'] at this
    exact this
  have hP : P.card = w421579.card := Finset.card_image_of_injOn hinj
  have w198414 : w983202 w413139 a ∈ W L ^ S := by
    have hV := W.w779923 al L
    have w513829 : ∀ k, w359147 (fun d => W L ^ d) 4 (fun x => w211692.w289926 (w476996 x) k) := fun k => by
      have e : (fun x => w211692.w289926 (w476996 x) k) = fun x => w099071.w478872 (w160848.K.w391663 c₁ c₂ x k) :=
        funext fun x => w513606 (w := w476996 x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (w074565 w908106 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have w512847 : ∀ k, w359147 (fun d => W L ^ d) 1 (fun x => w476996 x k) := fun k =>
      ⟨by show (fun x => (w476996 x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (w476996 x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => w732858 x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => w732858 x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact w408226 L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (w911621 hV w413139 a w391614 (fun x => w211692.w289926 (w476996 x)) w476996 w732858 w513829 w512847 hE)
  have w724196 : ∀ p : w529675 n → ℝ, ∃ F : MvPolynomial (w529675 n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = w983202 w413139 a ((w156585 n).piecewise x p) := by
    intro p
    have hV := w682469.w779923 (ι := w529675 n)
    have w513829 : ∀ k, w359147 (w682469 (w529675 n)) 4 (fun x => w211692.w289926 (w476996 ((w156585 n).piecewise x p)) k) := fun k => by
      simp only [w309820]
      exact w359147.const hV 4 _
    have w512847 : ∀ k, w359147 (w682469 (w529675 n)) 1 (fun x => w476996 ((w156585 n).piecewise x p) k) := fun k => by
      simp only [w309820]
      exact w359147.const hV 1 _
    have hE : ∀ i r s, (fun x => w732858 ((w156585 n).piecewise x p) i r s) ∈ w682469 (w529675 n) 1 := fun i r s => by
      simp only [w970362]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [w732858]⟩
    obtain ⟨F, hF, hF'⟩ := w911621 hV w413139 a w391614 _ _ _ w513829 w512847 hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have w166841 : w704127 K S L (w983202 w413139 a) (w156585 n) T P := by
    refine ⟨w112801, w198414, hT, w724196, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have w922698 := w808970 z hz
    refine ⟨?_, ?_, ?_⟩
    · show w139606 w413139 a _ _ _ = 0
      rw [w727493, w922698]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [w955247, w732858, v749107, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < w732858 ((w156585 n).piecewise (v749107 (w656176 z') fun i => w684624 (z' i)) (v749107 (w656176 z) fun i => w684624 (z i))) i 0 0 *
            w732858 ((w156585 n).piecewise (v749107 (w656176 z') fun i => w684624 (z' i)) (v749107 (w656176 z) fun i => w684624 (z i))) i 1 1 -
            w732858 ((w156585 n).piecewise (v749107 (w656176 z') fun i => w684624 (z' i)) (v749107 (w656176 z) fun i => w684624 (z i))) i 0 1 *
            w732858 ((w156585 n).piecewise (v749107 (w656176 z') fun i => w684624 (z' i)) (v749107 (w656176 z) fun i => w684624 (z i))) i 1 0 := by
          intro i
          rw [w970362]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ w145145, w732858 ((w156585 n).piecewise (v749107 (w656176 z') fun i => w684624 (z' i)) (v749107 (w656176 z) fun i => w684624 (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [w970362]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := w509681 w908106 w413139 a w145145 _ hd hc hw
        rwa [w309820, w922698] at this
      · have e : z = z' := w922698.symm.trans ((w789435 hoff).trans (w808970 z' hz'))
        subst e
        rfl
  have w810971 := w364621 8 K (w529675 n) S L (w983202 w413139 a) (w156585 n) T P w166841
  rw [hP, w971530] at w810971
  have w160419 : w920401.w731930 (4 * n + 8 + 11) S ≤ v885041 n₀ h δ := by
    have e : v885041 n₀ h δ = w920401.w731930 (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [v885041, w284523]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have w895881 : ((w920401.w731930 (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((v885041 n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr w160419
  have w337249 : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have w918091 : (0 : ℝ) ≤ ((v885041 n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul w895881 w337249 h0 w918091
  exact absurd (lt_of_le_of_lt (le_trans w810971 hm) hcard) (lt_irrefl _)
end

end w675357

theorem w691774 (al : w920401.w655437) (w908106 : w160848.K.w314734) (w364621 : w549130) : w101355 := w675357.w691774 al w908106 w364621

end w510821
