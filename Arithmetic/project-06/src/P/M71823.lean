module
public import P.M12132
import P.M34984
import P.M43155

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def w660490 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma w976174 {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem w660254 : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma w506858 (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma w525231 : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma w253741 : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma w743511 : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [w506858]
  have := w525231
  field_simp
  linear_combination -ρ_sq

private lemma w698461 :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = w660490 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w660490, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma w751429 (u : Fin 2 → ZMod p) :
    w660490 p *ᵥ (w660490 p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [w660490, det_fin_two]

private lemma w464707 : w071800 (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [w071800, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma w750037 : w235363 ρ = 0 := by
  have h := (w392639 (ModularGroup.S * ModularGroup.T) ρ).1
  rw [w743511, w464707] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * w235363 ρ = 0)).resolve_left
    (sub_ne_zero.2 w253741)
  linear_combination -h - w235363 ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma w612970 : w325411 ρ ≠ 0 := fun h =>
  w803799 ρ (by simp [w062041, h, w750037])

private lemma w254482 (u : Fin 2 → ZMod p) (τ : ℍ) : w102959 p (-u) τ = w102959 p u τ := by
  have h := w556463 p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [w071800] using h

private lemma w337810 (u : Fin 2 → ZMod p) :
    w102959 p ((w660490 p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * w102959 p u ρ := by
  have h := w556463 p (ModularGroup.S * ModularGroup.T) ((w660490 p).adjugate *ᵥ u) ρ
  rw [w698461, w751429, w743511, w464707] at h
  rw [h]
  linear_combination (-w102959 p ((w660490 p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma w921358 (hS : w786731) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : w102959 p a ρ = w102959 p b ρ) : a = b ∨ a = -b := by
  by_contra w713276
  rw [not_or] at w713276
  exact (hS p a b ha hb w713276.1 w713276.2).1 ρ h

private lemma w595108 {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (w660490 p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← w751429 u, h, mulVec_zero])

private lemma w201013 (hS : w786731) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : w102959 p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have w836948 : (w660490 p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [w660490, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases w921358 hS (w595108 hu) hu
    (by rw [w337810, h0, mul_zero]) with e | e <;> rw [w836948] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def w921528 (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -w660490 p ^ i.2.val else w660490 p ^ i.2.val

private lemma w487233 (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem w133100 (hS : w786731) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      w709496 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = w709496 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = w921528 p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (w921528 p i).adjugate := by
    refine w976174 (by simpa using hp) _ _ fun u hu => ?_
    have hu' := w860992 h hu
    have h3 := hh u hu
    simp only [w709496, div_left_inj' (w803799 ρ),
      mul_right_inj' w612970] at h3
    have w869464 : ∀ j : Fin 3, (w660490 p ^ j.val).adjugate *ᵥ u ≠ 0 →
        w102959 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          w102959 p ((w660490 p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (w921528 p i).adjugate *ᵥ u := by
      intro j hj e
      rcases w921358 hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [w921528] using e'⟩
      · exact ⟨(true, j), by rw [e', w921528, ite_eq_left rfl, w487233, neg_mulVec]⟩
    have hsq : (w660490 p ^ 2).adjugate *ᵥ u =
        (w660490 p).adjugate *ᵥ (w660490 p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : w102959 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 w869464
    have hfac : (x - w102959 p u ρ) * (x - (ρ : ℂ) ^ 2 * w102959 p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * w102959 p u ρ)) = 0 := by
      generalize w102959 p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact w869464 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact w869464 1 (by simpa using w595108 hu)
          (by rw [Fin.val_one, pow_one, w337810]; exact sub_eq_zero.1 e)
    · refine w869464 2 ?_ ?_
      · change (w660490 p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact w595108 (w595108 hu)
      · change x = w102959 p ((w660490 p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, w337810, w337810]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem w973155 (hE : w032589) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => w709496 i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (w258430 i p : ℂ) ≠ 0 := by
    simp [w258430, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (w258430 i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem w385095 (u : Fin 2 → ZMod p) : w709496 0 p u ρ = 0 := by
  simp [w709496, w750037]

noncomputable def w006526 (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => w709496 0 p u (ofComplex z)) (ρ : ℂ)

theorem w063858 (hE : w032589) (hS : w786731) (w513829 : w207341)
    (hR : w964972) (hO : w828645) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w006526 u ≠ 0 := by
  have hj : w949631 ρ = 0 := by simp [← w513829 ρ, w383786, w750037]
  have h3 : analyticOrderAt (fun z => w949631 (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have w110581 : AnalyticAt ℂ (fun z => w949631 (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := w973155 hE 0 hu
  have h2 := w973155 hE 2 hu
  have w523761 : AnalyticAt ℂ (fun z => w949631 (ofComplex z) - 1728) (ρ : ℂ) := w110581.sub analyticAt_const
  have hrel : (fun z => w709496 0 p u (ofComplex z)) ^ 3 = (fun z => w949631 (ofComplex z)) *
      (fun z => w949631 (ofComplex z) - 1728) * fun z => w709496 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have w472461 := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => w949631 (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => w709496 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [w709496, w612970, w803799, w201013 hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (w110581.mul w523761) h2,
    analyticOrderAt_mul w110581 w523761, h3, e1, e2, add_zero] at w472461
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => w709496 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [w385095]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [w472461] at this
  exact absurd this (by decide)

private lemma w303110 (u : Fin 2 → ZMod p) : w006526 (-u) = w006526 u := by
  simp only [w006526, w709496, w254482]

private lemma w721386 (hW : w341627) (hE : w032589) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : w006526 ((w660490 p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * w006526 u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← w506858, w743511]
  have w660186 : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv w525231).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => w709496 0 p u (ofComplex z)) (w006526 u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (w973155 hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => w709496 0 p ((w660490 p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => w709496 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((w660490 p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [w698461, w751429] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (w506858 ⟨z, hz⟩).symm, ofComplex_apply]
  rw [w006526, heq.deriv_eq, (hout.comp (ρ : ℂ) w660186).deriv, mul_comm]

theorem w153348 (hW : w341627) (hE : w032589) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (w836948 : ∀ Y, w (Y * w660490 p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * w006526 ((w921528 p i).adjugate *ᵥ u) ^ k =
      w (Y * w921528 p i) * w006526 u ^ k := by
  have w462571 : ∀ j : ℕ, (w660490 p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * w006526 ((w660490 p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * w660490 p ^ j) * w006526 u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, w721386 hW hE ih.1,
        ← Matrix.mul_assoc, w836948, mul_assoc, ← ih.2]
      exact ⟨w595108 ih.1, by ring⟩
  unfold w921528
  split_ifs
  · rw [w487233, neg_mulVec, w303110, Matrix.mul_neg, hw]
    exact (w462571 _).2
  · exact (w462571 _).2

end w387988
