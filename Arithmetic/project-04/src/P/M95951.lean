import P.M61363
import P.M09200
import P.M37953

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace w439130.w772194

open w848706 w365574

variable {N n : ℕ}

private lemma w772684 (C : Cone N n) {y V W : v506607 N} (hV : C.v864413 y V) (hW : C.v864413 y W) :
    C.v864413 y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma w189053 (C : Cone N n) {y V : v506607 N} (c : ℂ) (hV : C.v864413 y V) :
    C.v864413 y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma w778107 (C : Cone N n) {y V W : v506607 N} (hV : C.v864413 y V) (hW : C.v864413 y W) :
    C.v864413 y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma w645529 (C : Cone N n) {y : v506607 N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → v506607 N) (hV : ∀ i, C.v864413 y (V i)) : C.v864413 y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.v864413 y) (fun _ _ => w772684 C) (fun j => by simp)
    fun i _ => w189053 C (c i) (hV i)

private lemma w040359 {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma w909421 {m : ℕ} {F L : Fin m → v506607 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma w786552 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → v506607 N} (hM : w021741 M) (w573381 : w021741 v) :
    w021741 (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine w771559 fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact w080245 _ fun l _ => w385024 (w488618 (w488618 hM k) l) (w488618 w573381 l)

private lemma w449017 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → v506607 N} (hM : w021741 M) (w573381 : w021741 v) :
    w021741 (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine w771559 fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact w080245 _ fun l _ => w385024 (w488618 w573381 l) (w488618 (w488618 hM l) k)

private lemma w539788 {M M' : ℂ → Fin N → Fin N → ℂ} (hM : w021741 M) (hM' : w021741 M') :
    w021741 (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine w771559 fun k => w771559 fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact w080245 _ fun j _ => w385024 (w488618 (w488618 hM k) j) (w488618 (w488618 hM' j) l)

private lemma w763741 (w459078 : w817403) (C : Cone N n) {X : ℂ → v506607 N}
    (hX : w021741 X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, w021741 R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.v864413 (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.v864413 (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := w509463 C
  obtain ⟨g, hg, hg1⟩ := w459078 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (w771559 fun i => w373763 hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact w771559 fun k => w771559 fun l =>
      w080245 _ fun i _ => w385024 (w488618 hg i) (w373763 hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact w645529 C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem w022682 : w050798 := by
  intro w740395 w459078 w810842 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := w763741 w459078 C hX hXC
  obtain ⟨a, ha, w350689⟩ := w459078 (Fin N) X hX fun z hz => (hXC z hz).1
  have w029736 : ∀ z ∈ closedBall (0 : ℂ) 1, C.v864413 (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((w740395 N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with w799076
  have w403388 : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [w799076, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w790002 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.v864413 (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [w403388]; exact w778107 C ((hRT z hz).1 V) (w189053 C _ (w029736 z hz))
  have w745873 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [w403388, dotProduct_sub, dotProduct_smul, w350689 z hz, smul_eq_mul, mul_one, sub_self]
  have w769764 : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [w403388, (hRT z hz).2 _ (w029736 z hz), w350689 z hz, one_smul, sub_self]
  have w717890 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [w403388 (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (w790002 z hz V), w745873 z hz V, zero_smul, sub_zero]
  have w106624 : w021741 P := w771559 fun k => w771559 fun l => w231250 (w488618 (w488618 hR k) l)
    (w385024 (w488618 hX k) (w080245 _ fun j _ => w385024 (w488618 ha j)
      (w488618 (w488618 hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := w810842 N P w106624 fun z hz =>
    w040359 fun V => by rw [← Matrix.mulVec_mulVec, w717890 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((w740395 N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := w209581 _ hV.2.2
  set f : Fin n → v506607 N := fun j => Matrix.of (P 0) *ᵥ V j with w388461
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => w717890 0 h0 (V j)
  have w107070 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have w774620 : C.v864413 (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [w388461]
    simp only
    rw [w403388, (hRT 0 h0).2 _ w774620, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → v506607 N := fun z j => Matrix.of (U z) *ᵥ f j with w332491
  set L : ℂ → Fin (n + 1) → v506607 N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with w842274
  have w638418 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [w332491]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have w760459 : ∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N) b = if a = b then 1 else 0 := by
    intro z hz
    have w618193 : ∀ j, C.v864413 (X z) (B z j) := fun j => by rw [w638418 z hz j]; exact w790002 z hz _
    have w637352 : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [w842274, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (w029736 z hz), w350689 z hz]
      · simp only [w842274, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (w618193 k), w638418 z hz k, w745873 z hz]
      · simp only [w842274, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, w769764 z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [w842274, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← w638418 z hz k, w332491]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, w107070]
    refine ⟨⟨hXC z hz, fun b => ?_, w909421 w637352⟩, w637352⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using w029736 z hz
    · simpa using w618193 j
  have w513702 : w021741 B := w771559 fun j => w786552 hU (w264264 (f j))
  have w564446 : w021741 L := by
    refine w771559 fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [w842274] using w449017 hR ha
    · have h := w449017 (w539788 hW w106624) (w264264 (E := v506607 N) (ℓ j.succ))
      simp only [w842274, Fin.cons_succ]
      exact h
  obtain ⟨T1, w857782⟩ := w201360 hX
  obtain ⟨w074002, w944431⟩ := w201360 w513702
  obtain ⟨w561525, w828013⟩ := w201360 w564446
  refine ⟨max (max T1 w074002) w561525, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have w505982 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact w760459 _ w505982
  · exact w225626 (w857782 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact w225626 (w944431 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact w225626 (w828013 r hr) (le_max_right _ _)

end w439130.w772194
