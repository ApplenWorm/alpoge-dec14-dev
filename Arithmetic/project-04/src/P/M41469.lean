module
public import P.M12132

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w830789 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ Z, F Z = ∑ a : Fin 2 → ZMod p, ∑ b : Fin 2 → ZMod p, F !![a 0, b 0; a 1, b 1] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun w085426 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
    !![w085426.1 0, w085426.2 0; w085426.1 1, w085426.2 1]) (Function.bijective_iff_has_inverse.2
      ⟨fun Y => (fun i => Y i 0, fun i => Y i 1), fun w085426 => ?_, fun Y => ?_⟩) _ _
        fun _ => rfl).symm
  · ext i <;> fin_cases i <;> rfl
  · exact (Matrix.eta_fin_two Y).symm

private lemma w516161 (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
      if u = 0 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, ZMod.stdAddChar (a * u 1 - b * u 0) =
      ZMod.stdAddChar (a * u 1) * ZMod.stdAddChar (b * -u 0) := fun a b => by
    rw [← AddChar.map_add_eq_mul, mul_neg, sub_eq_add_neg]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, funext_iff, Fin.forall_fin_two, Pi.zero_apply, neg_eq_zero]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1, sq]

private lemma w286887 (f : (Fin 2 → ZMod p) → ℂ) (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, (∑ w, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0)) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) = (p : ℂ) ^ 2 * f u := by
  have h : ∀ v w : Fin 2 → ZMod p, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
        f w * ZMod.stdAddChar (v 0 * (u - w) 1 - v 1 * (u - w) 0) := fun v w => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, Pi.sub_apply, Pi.sub_apply]
    congr 2
    ring
  simp only [Finset.sum_mul, h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, w516161, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

private lemma w044369 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    w246524 (w246524 φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := w286887 (fun w => φ !![Y 0 0, w 0; Y 1 0, w 1]) fun i => Y i 1
  simp only [← Matrix.eta_fin_two] at h
  simp only [w246524, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc (p : ℂ)⁻¹, ← Finset.mul_sum, h]
  field_simp

private lemma w281644 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (w390277 f) Y = w246524 f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := w286887 (fun a => ∑ b : Fin 2 → ZMod p,
    f !![a 0, b 0; a 1, b 1] * ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) fun i => Y i 1
  have e : ∀ v : Fin 2 → ZMod p, w390277 f !![Y 0 0, v 0; Y 1 0, v 1] =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a : Fin 2 → ZMod p, (∑ b : Fin 2 → ZMod p, f !![a 0, b 0; a 1, b 1] *
        ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) *
          ZMod.stdAddChar (a 0 * v 1 - a 1 * v 0) := by
    intro v
    simp only [w390277, w830789, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp [w624301, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hY : Y * !![0, -1; 1, 0] = !![Y 0 1, -Y 0 0; Y 1 1, -Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [w246524, e, mul_assoc ((p : ℂ) ^ 2)⁻¹, ← Finset.mul_sum, h, hY,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

private lemma w146102 {x : ℂ} (hx : x ∈ (w177084 I).lattice) :
    Complex.I * x ∈ (w177084 I).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [w177084, coe_I, Int.cast_neg]
  linear_combination (-(n : ℂ)) * Complex.I_sq

private def w945751 : (w177084 I).lattice ≃ (w177084 I).lattice where
  toFun l := ⟨Complex.I * l, w146102 l.2⟩
  invFun l := ⟨-Complex.I * l, by rw [neg_mul]; exact neg_mem (w146102 l.2)⟩
  left_inv l := Subtype.ext (by
    change -Complex.I * (Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)
  right_inv l := Subtype.ext (by
    change Complex.I * (-Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)

private lemma w105857 : (w177084 I).G 6 = 0 := by
  rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← w945751.tsum_eq]
  congr 1 with l
  change ((Complex.I * l) ^ 6)⁻¹ = -((l : ℂ) ^ 6)⁻¹
  have w911673 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, w911673, neg_one_mul, inv_neg]

private lemma w026557 : w325411 I = 0 := by
  simp [w325411, PeriodPair.g₃, w105857]

private lemma w103785 (hS : w786731) (w513829 : w207341) (hO : w828645) :
    w062041 I ≠ 0 := by
  let p := 2
  intro h0
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have hab : (![1, 0] : Fin 2 → ZMod p) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
  have hab' : (![1, 0] : Fin 2 → ZMod p) ≠ -![0, 1] := fun h => by simpa using congrFun h 0
  obtain ⟨w713276, m, A, β, β', -, h1, h2⟩ := hS p _ _ ha hb hab hab'
  set u := w579167 p ![1, 0] ![0, 1] with hu
  have hc : ContinuousAt (fun τ => ((p : ℂ) ^ m * u τ) * ((p : ℂ) ^ m / u τ)) I :=
    h1.1.continuous.continuousAt.mul h2.1.continuous.continuousAt
  have hu0 : u I = 0 := by simp [hu, w579167, h0]
  have hpos : (0 : ℝ) < ‖((p : ℂ) ^ m) ^ 2‖ := by
    exact norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
  have w000881 : ∀ᶠ τ in nhds I, w949631 τ = 0 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hpos)] with τ hτ
    have w078937 : u τ = 0 := by
      by_contra hne'
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have : (p : ℂ) ^ m * u τ * ((p : ℂ) ^ m / u τ) = ((p : ℂ) ^ m) ^ 2 := by
        field_simp
      simp only [hu0, mul_zero, div_zero, dist_zero_right, this] at hτ
      exact lt_irrefl _ hτ
    have hd : w062041 τ = 0 := by
      simp only [hu, w579167, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, sub_eq_zero] at w078937
      exact w078937.resolve_left (w713276 τ)
    rw [← w513829, w383786, hd, div_zero]
  have hcont : ContinuousAt ofComplex (I : ℂ) :=
    (mdifferentiableAt_ofComplex (by simp : 0 < (I : ℂ).im)).continuousAt
  rw [ContinuousAt, ofComplex_apply] at hcont
  have hz : ∀ᶠ z in nhds (I : ℂ), w949631 (ofComplex z) - w949631 I = 0 :=
    (hcont.eventually w000881).mono fun z hz => by rw [hz, w000881.self_of_nhds, sub_zero]
  have h3 := hO I
  rw [analyticOrderAt_eq_top.2 hz, w000881.self_of_nhds] at h3
  simp at h3

private lemma w447403 (hS : w786731) (w513829 : w207341) (hO : w828645) :
    w235363 I ≠ 0 := by
  intro h
  apply w103785 hS w513829 hO
  simp [w062041, h, w026557]

private lemma w308344 (hS : w786731) (w513829 : w207341) (hO : w828645) : w949631 I = 1728 := by
  have h4 := w447403 hS w513829 hO
  rw [← w513829, w383786, w062041, w026557]
  field_simp
  ring

omit [Fact p.Prime] in
private lemma w087287 (v : Fin 2 → ZMod p) : w709496 0 p v I = 0 := by
  simp [w709496, w026557]

private lemma w231363 (hS : w786731) {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : w102959 p a I = w102959 p b I) : b = a ∨ b = -a := by
  by_contra w713276
  push Not at w713276
  exact (hS p a b ha hb (Ne.symm w713276.1) fun h' => w713276.2 (by rw [h', neg_neg])).1 I h

private def v421674 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private lemma w968515 (a : Fin 2 → ZMod p) : (v421674 p).mulVec a = ![-a 1, a 0] := by
  ext i
  fin_cases i <;> simp [v421674, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma w934105 : v421674 p ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v421674, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma w314842 (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ![-a 1, a 0] ≠ 0 ∧ ![-a 1, a 0] ≠ a ∧ ![-a 1, a 0] ≠ -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have key : a 0 = 0 → a 1 = 0 → False := fun h0 h1 =>
    ha (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply] at e0 e1
  · exact key e1 (neg_eq_zero.1 e0)
  · have h1 : a 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -e1 - e0 : (2 : ZMod p) * a 1 = 0)).resolve_left h2
    exact key (by rw [e1, h1]) h1
  · have h0 : a 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e0 : (2 : ZMod p) * a 0 = 0)).resolve_left h2
    exact key h0 (by linear_combination h0 - e0)

private lemma w124012 (hW : w341627) (k : Fin 3) (a : Fin 2 → ZMod p) (τ : ℍ) :
    w709496 k p ((v421674 p).mulVec a) (ModularGroup.S • τ) = w709496 k p a τ := by
  rw [← hW k p ModularGroup.S a]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, v421674]

omit [Fact p.Prime] in
private lemma w456888 (hS : w786731) (w513829 : w207341) (hO : w828645)
    {a b : Fin 2 → ZMod p} (h : w709496 1 p b I = w709496 1 p a I) :
    w102959 p b I = w102959 p a I ∨ w102959 p b I = -w102959 p a I := by
  have h4 := w447403 hS w513829 hO
  have hd := w103785 hS w513829 hO
  simp only [w709496] at h
  field_simp at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

private lemma w163226 (hW : w341627) (hS : w786731) (w513829 : w207341) (hO : w828645)
    (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    w102959 p ![-a 1, a 0] I = -w102959 p a I ∧ w102959 p a I ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := w314842 hp ha
  have w713276 : w102959 p ![-a 1, a 0] I ≠ w102959 p a I := (hS p _ _ h0 ha h1 h2).1 I
  have h := w124012 hW 1 a I
  rw [show ModularGroup.S • I = I by rw [modular_S_smul]; ext; simp, w968515] at h
  have e := (w456888 hS w513829 hO h).resolve_left w713276
  exact ⟨e, fun h => w713276 (by rw [e, h, neg_zero])⟩

private lemma w849510 (hW : w341627) (hS : w786731)
    (w513829 : w207341) (hO : w828645) (hp : 1000 ≤ p) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : w709496 1 p b I = w709496 1 p a I) :
    ∃ n : Fin 4, b = (v421674 p ^ n.val).mulVec a := by
  have h3 : v421674 p ^ 3 = -v421674 p := by rw [pow_succ, w934105, neg_one_mul]
  rcases w456888 hS w513829 hO h with hx | hx
  · rcases w231363 hS ha hb hx.symm with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨2, by simp [e, w934105, Matrix.neg_mulVec]⟩
  · rcases w231363 hS (w314842 hp ha).1 hb
      (by rw [(w163226 hW hS w513829 hO hp ha).1, hx]) with e | e
    · exact ⟨1, by rw [e, Fin.val_one, pow_one, w968515]⟩
    · exact ⟨3, by
        rw [e, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3, Matrix.neg_mulVec, w968515]⟩

private lemma w228597 (hp : 1000 ≤ p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ n : Fin 4, M.mulVec a = (v421674 p ^ n.val).mulVec a) :
    ∃ n : ℕ, M = v421674 p ^ n := by
  have w713276 : ∀ t : ZMod p, (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun t e => by
    simpa using congrFun e 0
  choose n hn using fun t => h _ (w713276 t)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt n
    (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨n s, ?_⟩
  have hs := hn s
  have ht := hn t
  rw [← e] at ht
  generalize v421674 p ^ (n s).val = U at hs ht
  have w908846 : ∀ i, M i 1 = U i 1 ∧ M i 0 = U i 0 := fun i => by
    have e1 := congrFun hs i
    have e2 := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e1 e2
    have w694113 : M i 1 = U i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination e1 - e2)
    exact ⟨w694113, by linear_combination e1 - s * w694113⟩
  ext i j
  fin_cases j
  exacts [(w908846 i).2, (w908846 i).1]

private lemma w086001 (hE : w032589) (k : Fin 3) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : AnalyticAt ℂ (fun z => w709496 k p a (ofComplex z)) Complex.I := by
  obtain ⟨β, -, hβ, -⟩ := hE k p a ha
  have hm : (w258430 k p : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h1 := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp))
  have h2 : (fun z => w709496 k p a (ofComplex z)) = fun z => (w258430 k p : ℂ)⁻¹ *
      ((fun τ => w258430 k p * w709496 k p a τ) ∘ ofComplex) z := by
    funext z
    simp [hm]
  rw [h2]
  exact analyticAt_const.mul h1

private lemma w003609 : ofComplex Complex.I = I := ofComplex_apply I

private noncomputable def w006526 (a : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => w709496 0 p a (ofComplex z)) Complex.I

private lemma w063858 (hW : w341627) (hE : w032589) (hS : w786731)
    (w513829 : w207341) (hR : w964972) (hO : w828645) (hp : 1000 ≤ p) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : w006526 a ≠ 0 := by
  intro h
  have h0 := w086001 hE 0 ha
  have h1 := w086001 hE 1 ha
  have hj : analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - 1728) Complex.I = 2 := by
    simpa [w308344 hS w513829 hO] using hO I
  have w110581 : AnalyticAt ℂ (fun z : ℂ => w949631 (ofComplex z) - 1728) Complex.I :=
    (analyticOrderAt_ne_zero.1 (by rw [hj]; norm_num)).1
  have w170498 : analyticOrderAt (fun z => w709496 1 p a (ofComplex z)) Complex.I = 0 := by
    rw [h1.analyticOrderAt_eq_zero, w003609]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (w447403 hS w513829 hO))
      (pow_ne_zero _ (w163226 hW hS w513829 hO hp ha).2)) (w103785 hS w513829 hO)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => w709496 0 p a (ofComplex z)) Complex.I := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, w003609, w087287]
    · rw [iteratedDeriv_one]
      exact h
  have e : (fun z => w709496 0 p a (ofComplex z)) * (fun z => w709496 0 p a (ofComplex z)) =
      (fun z : ℂ => w949631 (ofComplex z) - 1728) * fun z => w709496 1 p a (ofComplex z) := by
    funext z
    simpa [sq] using (hR p a (ofComplex z)).1
  have e2 := congrArg (analyticOrderAt · Complex.I) e
  simp only [analyticOrderAt_mul h0 h0, analyticOrderAt_mul w110581 h1, hj, w170498] at e2
  have h3 := add_le_add h2 h2
  rw [e2] at h3
  exact absurd h3 (by decide)

private lemma w716039 (hW : w341627) (hE : w032589) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : w006526 ((v421674 p).mulVec a) = -w006526 a := by
  have hb : (v421674 p).mulVec a ≠ 0 := by
    rw [w968515]
    exact (w314842 hp ha).1
  have hI : (-Complex.I)⁻¹ = Complex.I := by simp
  have hinv : HasDerivAt (fun z : ℂ => (-z)⁻¹) (-1) Complex.I := by
    convert (hasDerivAt_neg Complex.I).inv (neg_ne_zero.2 Complex.I_ne_zero) using 1
    simp
  have hd := (w086001 hE 0 hb).differentiableAt.hasDerivAt
  rw [← hI] at hd
  have hc := hd.comp Complex.I hinv
  have w000881 : (fun z => w709496 0 p a (ofComplex z)) =ᶠ[nhds Complex.I]
      (fun z => w709496 0 p ((v421674 p).mulVec a) (ofComplex z)) ∘ fun z : ℂ => (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)] with z hz
    rw [← w124012 hW, ofComplex_apply_of_im_pos hz, modular_S_smul,
      Function.comp_apply, ← ofComplex_apply (UpperHalfPlane.mk _ _)]
  rw [w006526, w006526, (hc.congr_of_eventuallyEq w000881).deriv, hI]
  ring

private lemma w297132 (hW : w341627) (hE : w032589) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (n : ℕ) : (v421674 p ^ n).mulVec a ≠ 0 ∧
      w006526 ((v421674 p ^ n).mulVec a) = (-1) ^ n * w006526 a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, w716039 hW hE hp ih.1, ih.2,
      w968515]
    exact ⟨(w314842 hp ih.1).1, by ring⟩

private noncomputable def w771556 (h : GL (Fin 2) (ZMod p)) (τ : ℍ)
    (w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec w136914.2.1) τ

private noncomputable def w990086 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
  w246524 fun Y => w (Y * (h⁻¹ : GL (Fin 2) (ZMod p)))

private lemma w070640 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    ∑ Y₀, w Y₀ * w154874 f Y₀ 0 X τ =
      ∑ h, w990086 w h X * MvPolynomial.aeval (w771556 h τ) f := by
  have key : ∀ Y, ∑ Y₀, w Y₀ * w597505 f Y₀ 0 Y τ = ∑ h : GL (Fin 2) (ZMod p),
      w (Y * (h⁻¹ : GL (Fin 2) (ZMod p))) * MvPolynomial.aeval (w771556 h τ) f := by
    intro Y
    simp only [w597505, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← Units.mul_inv_eq_iff_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  calc ∑ Y₀, w Y₀ * w154874 f Y₀ 0 X τ
      = w246524 (fun Y => ∑ Y₀, w Y₀ * w597505 f Y₀ 0 Y τ) X := by
        simp only [w154874, w246524, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [key, w990086, w246524, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma w312959 (hW : w341627) (hE : w032589) (hG : w673922)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    (fun X τ => ∑ h, w990086 w h X * MvPolynomial.eval (w771556 h τ) g) ∈
      Submodule.span ℂ {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ | w935269 F} := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : (fun X τ => ∑ h, w990086 w h X *
        MvPolynomial.eval (w771556 h τ) (MvPolynomial.monomial m a)) =
        a • ∑ Y₀, w Y₀ • w154874 (MvPolynomial.monomial m 1) Y₀ 0 := by
      funext X τ
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w070640,
        MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y₀ _ => Submodule.smul_mem _ _
      (Submodule.subset_span (w868824 hW hE hG _ _ _)))
  | add f g hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext X τ
    simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

open Classical in
private lemma w850524 {ι σ : Type*} [Fintype ι] (x : ι → σ → ℂ) (x₀ : σ → ℂ) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (x i) g = if x i = x₀ then 1 else 0 := by
  have h : ∀ i, ∃ g : MvPolynomial σ ℂ, MvPolynomial.eval x₀ g = 1 ∧
      (x i ≠ x₀ → MvPolynomial.eval (x i) g = 0) := by
    intro i
    by_cases hi : x i = x₀
    · exact ⟨1, map_one _, fun h => absurd hi h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
      refine ⟨MvPolynomial.C (x₀ s - x i s)⁻¹ * (MvPolynomial.X s - MvPolynomial.C (x i s)),
        ?_, fun _ => by simp⟩
      simp [sub_ne_zero.2 hs.symm]
  choose g hg using h
  refine ⟨∏ i, g i, fun i => ?_⟩
  rw [map_prod]
  split_ifs with hi
  · simp [hi, fun j => (hg j).1]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg i).2 hi)

private lemma w753246 (hE : w032589) (h : GL (Fin 2) (ZMod p))
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (w771556 h (ofComplex z)) g) Complex.I := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f w136914 hf =>
    simpa [w771556] using hf.fun_mul
      (w086001 hE w136914.1 (w860992 h w136914.2.2)).differentiableAt

private lemma w375997 (hW : w341627) (hS : w786731) (w513829 : w207341)
    (hO : w828645) (hp : 1000 ≤ p) {h : GL (Fin 2) (ZMod p)}
    (e : w771556 h I = w771556 1 I) :
    ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = v421674 p ^ n ∧
      ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = v421674 p ^ n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = v421674 p ^ n :=
    w228597 hp fun a ha =>
      w849510 hW hS w513829 hO hp ha (w860992 h ha)
        (by simpa [w771556] using congrFun e (1, ⟨a, ha⟩))
  refine ⟨n, hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  have w557112 := congrArg Matrix.det hn
  rw [Matrix.det_adjugate, Matrix.det_pow] at w557112
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, v421674, Matrix.det_fin_two_of,
    mul_zero, mul_one, zero_sub, neg_neg, one_pow] at w557112
  rw [← hn, Matrix.mul_adjugate, w557112, one_smul]

private lemma w540665 {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {ε : ℂ}
    (hU : ∀ X, w390277 v X = ε * v X) {h : GL (Fin 2) (ZMod p)} {n : ℕ}
    (hn : ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = v421674 p ^ n)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w990086 (w246524 v) h X = ε ^ n * v X := by
  have w745081 : ∀ (c : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Y,
      w246524 (fun Z => c * f Z) Y = c * w246524 f Y := by
    intro c f Y
    simp only [w246524, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have w462571 : ∀ (m : ℕ) Y,
      w246524 v (Y * v421674 p ^ m) = ε ^ m * w246524 v Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro Y
      rw [pow_succ, ← Matrix.mul_assoc, v421674, ← w281644,
        show w390277 v = fun Z => ε * v Z from funext hU, w745081, ← v421674, ih]
      ring
  rw [w990086, hn]
  simp only [w462571]
  rw [w745081, w044369]

theorem w768294 (hW : w341627) (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341)
    (hR : w964972) (hO : w828645) (hp : 1000 ≤ p) (k : ℕ) (hk : k < 2) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (w573381 : ∀ X, v (-X) = v X) (hU : ∀ X, w390277 v X = (-1) ^ k * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, w935269 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = v X := by
  classical
  have _ := w573381
  obtain ⟨g, hg⟩ := w850524 (fun h : GL (Fin 2) (ZMod p) => w771556 h I)
    (w771556 1 I)
  set T := Finset.univ.filter fun h : GL (Fin 2) (ZMod p) => w771556 h I = w771556 1 I
    with hT
  have hN : (T.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [hT]⟩)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun e => by simpa using congrFun e 0
  have hD := w063858 hW hE hS w513829 hR hO hp ha
  obtain ⟨n, a, F, hF⟩ := Submodule.mem_span_set'.1 (w312959 hW hE hG
    (w246524 v) (MvPolynomial.C ((T.card : ℂ) * w006526 ![(1 : ZMod p), 0] ^ k)⁻¹ *
      MvPolynomial.X (0, ⟨_, ha⟩) ^ k * g))
  refine ⟨n, fun i => (F i).1, a, fun i => (F i).2, fun X => ?_⟩
  have e : (fun z => ∑ i, a i * (F i).1 X (ofComplex z)) = fun z => ∑ h,
      w990086 (w246524 v) h X *
        (((T.card : ℂ) * w006526 ![(1 : ZMod p), 0] ^ k)⁻¹ *
          w771556 h (ofComplex z) (0, ⟨_, ha⟩) ^ k *
            MvPolynomial.eval (w771556 h (ofComplex z)) g) := by
    funext z
    simpa using congrFun (congrFun hF X) (ofComplex z)
  have hsum : ∀ d : GL (Fin 2) (ZMod p) → ℂ, (∀ h ∈ T, d h = (T.card : ℂ)⁻¹ * v X) →
      ∑ h, d h * MvPolynomial.eval (w771556 h I) g = v X := by
    intro d hd
    simp only [hg, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  interval_cases k
  · refine ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simp only [iteratedDeriv_zero, w003609, ← mul_assoc]
    refine hsum _ fun h hh => ?_
    obtain ⟨m, -, hm⟩ := w375997 hW hS w513829 hO hp (Finset.mem_filter.1 hh).2
    rw [w540665 hU hm]
    simp [mul_comm]
  · refine ⟨fun l hl => ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      simp [w003609, w771556,   w087287]
    · have w197245 := HasDerivAt.fun_sum (u := Finset.univ) fun (h : GL (Fin 2) (ZMod p)) _ =>
        ((((w086001 hE 0
          (w860992 h ha)).differentiableAt.hasDerivAt.const_mul
            ((T.card : ℂ) * w006526 ![(1 : ZMod p), 0])⁻¹).mul
          (w753246 hE h g).hasDerivAt).const_mul
            (w990086 (w246524 v) h X))
      simp only [iteratedDeriv_one, pow_one]
      refine w197245.deriv.trans ?_
      simp only [w003609, w087287, mul_zero, zero_mul, add_zero, ← mul_assoc]
      refine hsum _ fun h hh => ?_
      obtain ⟨m, hm', hm⟩ :=
        w375997 hW hS w513829 hO hp (Finset.mem_filter.1 hh).2
      rw [w540665 hU hm, hm', ← w006526,
        (w297132 hW hE hp ha m).2]
      have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [pow_one]
      field_simp
      rw [hsq]
      ring

end w387988
