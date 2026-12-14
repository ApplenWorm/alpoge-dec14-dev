import P.M98322
import P.M09200
import P.M37953
import P.M16895
import P.M14221

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace w439130.w772194.v795747

open w439130.w772194 w439130.w772194.w848706 w439130.w772194.w365574 w763078 w998062

variable {N n : ℕ}

private lemma w948360 (C : Pair N n) (y : v506607 N) (c : v506607 C.R) :
    v279246 C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [v279246]⟩

private lemma w612844 (C : Pair N n) {y : v506607 N} (hy : y ∈ C.w715738) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact w948360 C y c

private lemma w887451 (C : Pair N n) {y : v506607 N} (hy : y ∈ C.w715738) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma w229438 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, w021741 (f i)) :
    w021741 (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w264264 (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact w385024 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma w338282 {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, w021741 fun z => M z i j) :
    w021741 fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact w080245 _ fun σ _ => w385024 (w264264 _) (w229438 _ fun i _ => hM _ _)

private lemma w350126 (C : Pair N n) {y : v506607 N} (hy : y ∈ C.w715738) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma w877287 (C : Pair N n) (y : v506607 N) (c : v506607 C.R) :
    v279246 C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [v279246]

private lemma w306926 (w459078 : w817403) (C : Pair N n) {X : ℂ → v506607 N} (hX : w021741 X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, w021741 S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        v279246 C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → v506607 C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with w885043
  have w509353 : ∀ i l, w021741 fun z => V z i l := fun i l => w373763 hX _
  set w236842 : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → v506607 C.P → ℂ :=
    fun p z a w => (w060801 (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with w700477
  have w070711 : ∀ p a w, w021741 fun z => w236842 p z a w := by
    intro p a w
    refine w338282 fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [w060801] using w264264 (w (p.2 j))
    · simpa [w060801] using w509353 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : w021741 m := w771559 fun p => w338282 fun a b => w509353 _ _
  obtain ⟨g, hg, hg1⟩ := w459078 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := w344349 (V z) (w350126 C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    w236842 p z a (Pi.single k 1), ?_, ?_⟩
  · exact w771559 fun i => w771559 fun k => w080245 _ fun p _ => w385024 (w488618 hg p)
      (w080245 _ fun a _ => w385024 (w264264 _) (w070711 p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := w291925 _ (w350126 C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * w236842 p z a w) • V z (p.1 a) := fun p =>
    w666782 (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have w745081 : ∀ p a, w236842 p z a w = ∑ k, w k * w236842 p z a (Pi.single k 1) := fun p a => by
    simp only [w700477]
    rw [w810573]
    rfl
  have hS : v279246 C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * w236842 p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * w236842 p z a w) • V z (p.1 a) := by
    rw [w877287]
    ext l
    simp only [w745081, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [w885043]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma w909421 {m P : ℕ} {F L : Fin m → v506607 P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma w040359 {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma w786552 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → v506607 k} (hM : w021741 M)
    (w573381 : w021741 v) : w021741 (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine w771559 fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact w080245 _ fun l _ => w385024 (w488618 (w488618 hM i) l) (w488618 w573381 l)

private lemma w449017 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → v506607 m} (hM : w021741 M)
    (w573381 : w021741 v) : w021741 (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine w771559 fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact w080245 _ fun l _ => w385024 (w488618 w573381 l) (w488618 (w488618 hM l) i)

private lemma w539788 {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : w021741 M) (hM' : w021741 M') :
    w021741 (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine w771559 fun k => w771559 fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact w080245 _ fun j _ => w385024 (w488618 (w488618 hM k) j) (w488618 (w488618 hM' j) l)

theorem w013172 : w711002 := by
  intro w459078 w810842 N n C X hX hXC
  set w623691 : ℂ → Submodule ℂ (v506607 C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with w591657
  obtain ⟨S, hS, w226031⟩ := w306926 w459078 C hX hXC
  set e : ℂ → v506607 C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with w768611
  have he : w021741 e := w771559 fun l => w373763 hX _
  have w706962 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ w623691 z := fun z hz => w612844 C (hXC z hz)
  obtain ⟨a, ha, w350689⟩ := w459078 (Fin C.P) e he fun z hz => w887451 C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with w726349
  have w666257 : ∀ z w, Matrix.of (R z) *ᵥ w = v279246 C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [w726349, v279246, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w625289 : w021741 R := w771559 fun l => w771559 fun k =>
    w080245 _ fun i _ => w385024 (w373763 hX _) (w488618 (w488618 hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ w623691 z) ∧
      ∀ w ∈ w623691 z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [w666257]; exact w948360 C _ _, fun w hw => by rw [w666257]; exact w226031 z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with w799076
  have w403388 : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [w799076, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w790002 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ w623691 z := fun z hz w => by
    rw [w403388]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (w706962 z hz))
  have w745873 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [w403388, dotProduct_sub, dotProduct_smul, w350689 z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [w403388, (hRT z hz).2 _ (w706962 z hz), w350689 z hz, one_smul, sub_self]
  have w717890 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [w403388 (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (w790002 z hz w), w745873 z hz w, zero_smul, sub_zero]
  have w106624 : w021741 P := w771559 fun k => w771559 fun l => w231250 (w488618 (w488618 w625289 k) l)
    (w385024 (w488618 he k) (w080245 _ fun j _ => w385024 (w488618 ha j)
      (w488618 (w488618 w625289 j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := w810842 C.P P w106624 fun z hz =>
    w040359 fun w => by rw [← Matrix.mulVec_mulVec, w717890 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, w418219, w784762⟩ := w398420 (w623691 0) (w350126 C (hXC 0 h0)) (a 0) (e 0)
    (w706962 0 h0) (w350689 0 h0)
  obtain ⟨ℓ, hℓ⟩ := w209581 f w418219
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [w403388, (hRT 0 h0).2 _ (w784762 j).1, (w784762 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → v506607 C.P := fun z j => Matrix.of (U z) *ᵥ f j with w332491
  set L : ℂ → Fin (n + 1) → v506607 C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with w842274
  set c : ℂ → Fin n → v506607 C.R := fun z j => Matrix.of (S z) *ᵥ B z j with w839225
  have w638418 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [w332491]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have w739831 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ w623691 z := fun z hz j => by
    rw [w638418 z hz j]; exact w790002 z hz _
  have w289654 : ∀ z ∈ closedBall (0 : ℂ) 1, C.v157218 (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.v157218, Fin.cons_succ, w839225]
      rw [w226031 z hz _ (w739831 z hz j)]
  have w637352 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.v157218 (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [w289654 z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [w842274, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (w706962 z hz), w350689 z hz]
    · simp only [w842274, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (w739831 z hz k), w638418 z hz k, w745873 z hz]
    · simp only [w842274, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [w842274, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← w638418 z hz k, w332491]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have w513702 : w021741 B := w771559 fun j => w786552 hU (w264264 (f j))
  have w145371 : w021741 c := w771559 fun j => w786552 hS (w488618 w513702 j)
  have w564446 : w021741 L := by
    refine w771559 fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [w842274] using w449017 w625289 ha
    · have h := w449017 (w539788 hW w106624) (w264264 (E := v506607 C.P) (ℓ j))
      simp only [w842274, Fin.cons_succ]
      exact h
  obtain ⟨T1, w857782⟩ := w201360 hX
  obtain ⟨w074002, w944431⟩ := w201360 w145371
  obtain ⟨w561525, w828013⟩ := w201360 w564446
  refine ⟨max (max T1 w074002) w561525, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have w505982 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ w505982, w637352 _ w505982⟩
  · exact w225626 (w857782 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact w225626 (w944431 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact w225626 (w828013 r hr) (le_max_right _ _)

end w439130.w772194.v795747
