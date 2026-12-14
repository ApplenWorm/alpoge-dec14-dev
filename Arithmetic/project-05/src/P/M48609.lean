import P.M94622

noncomputable section
namespace w439130.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma w296055 (P Q : R[X][X]) (e : ℕ × ℕ) : w112503 (P + Q) e = w112503 P e + w112503 Q e := by
  simp [w112503]

lemma w471993 (P : R[X][X]) (e : ℕ × ℕ) : w112503 (-P) e = -w112503 P e := by
  simp [w112503]

lemma w750618 (e : ℕ × ℕ) : w112503 (0 : R[X][X]) e = 0 := by
  simp [w112503]

lemma w393078 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    w112503 (∑ i ∈ s, f i) e = ∑ i ∈ s, w112503 (f i) e := by
  simp [w112503]

lemma w372019 (c : R) (P : R[X][X]) (e : ℕ × ℕ) : w112503 (C (C c) * P) e = c * w112503 P e := by
  simp [w112503, coeff_C_mul]

lemma w735321 (e f : ℕ × ℕ) : w112503 (w799082 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [w112503, w799082, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma w981067 (A T : ℕ) : Function.Injective (w554553 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [w554553, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma w047540 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (w554553 A T k).1 ≤ A ∧ (w554553 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma w042781 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, w554553 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [w554553]⟩

def v997145 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * w799082 (w554553 A T k)

lemma w290485 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    w112503 (v997145 A T v) e = ∑ k, if w554553 A T k = e then v k else 0 := by
  simp only [v997145, w393078, w372019, w735321, mul_ite, mul_one, mul_zero]

lemma w776235 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    w112503 (v997145 A T v) (w554553 A T k) = v k := by
  rw [w290485, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(w981067 A T).ne hl]
  · simp

lemma w006306 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : w112503 (v997145 A T v) e = 0 := by
  rw [w290485]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact w047540 A T k

lemma w061922 {A T : ℕ} {P : R[X][X]} :
    w759515 A T P ↔ ∀ e : ℕ × ℕ, w112503 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [w112503, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma w952224 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : w759515 A T (v997145 A T v) :=
  w061922.mpr fun _ he => by_contra fun h => he (w006306 v h)

lemma w864014 {A T : ℕ} {P : R[X][X]} (hP : w759515 A T P) :
    v997145 A T (fun k => w112503 P (w554553 A T k)) = P := by
  ext i j
  change w112503 _ (i, j) = w112503 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := w042781 (e := (i, j)) h.1 h.2
    rw [← hk, w776235]
  · rw [w006306 _ h]
    by_contra hc
    exact h (w061922.mp hP (i, j) (Ne.symm hc))

lemma w151049 {A T : ℕ} {P : R[X][X]} (hP : w759515 A T P)
    (h : ∀ k, w112503 P (w554553 A T k) = 0) : P = 0 := by
  rw [← w864014 hP]
  simp [h, v997145]

private lemma w759515.mono {A T A' T' : ℕ} {P : R[X][X]} (h : w759515 A T P) (hA : A ≤ A') (hT : T ≤ T') :
    w759515 A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma w404864 {A T : ℕ} : w759515 A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma w759515.v338785 {A T : ℕ} {P : R[X][X]} (c : R) (hP : w759515 A T P) : w759515 A T (C (C c) * P) :=
  w061922.mpr fun e he => w061922.mp hP e (by rw [w372019] at he; exact right_ne_zero_of_mul he)

private lemma w759515.add {A T : ℕ} {P Q : R[X][X]} (hP : w759515 A T P) (hQ : w759515 A T Q) : w759515 A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma w759515.v480196 {A T : ℕ} {P : R[X][X]} (hP : w759515 A T P) : w759515 A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma w759515.v121055 {A T : ℕ} {P Q : R[X][X]} (hP : w759515 A T P) (hQ : w759515 A T Q) : w759515 A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.v480196

private lemma w759515.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : w759515 A T P) (hQ : w759515 A' T' Q) :
    w759515 (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma w759515.v367928 {A T : ℕ} {P : R[X][X]} (hP : w759515 A T P) : w759515 (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma w569746 (u : R[X][X]) (j : ℕ) : (w632723 u).coeff j = derivative (u.coeff j) := by
  simp only [w632723, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma w759515.w632723 {A T : ℕ} {P : R[X][X]} (hP : w759515 A T P) : w759515 A T (w632723 P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [w569746, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [w569746]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma w396159 (P Q : R[X][X]) : w632723 (P + Q) = w632723 P + w632723 Q := by
  ext1 j; simp [w569746]

lemma w086804 (c : R) (P : R[X][X]) : w632723 (C (C c) * P) = C (C c) * w632723 P := by
  ext1 j; simp [w569746, coeff_C_mul]

lemma w464935 (G P Q : R[X][X]) : w885033 G (P + Q) = w885033 G P + w885033 G Q := by
  simp only [w885033, w312041, w396159, derivative_add]; ring

lemma w670570 (G : R[X][X]) (c : R) (P : R[X][X]) :
    w885033 G (C (C c) * P) = C (C c) * w885033 G P := by
  simp only [w885033, w312041, w086804, derivative_C_mul]; ring

lemma w653942 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    w885033 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * w885033 G (m k) := by
  classical
  refine Finset.induction_on s (by simp [w885033, w312041, w632723]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, w464935, w670570, ih]

lemma w801523 (G : R[X][X]) : w885033 G (derivative G) = 0 := by
  simp [w885033]

lemma w688847 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    w112503 (P.map (mapRingHom φ)) e = φ (w112503 P e) := by
  simp [w112503, coeff_map]

lemma w401813 {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (w632723 u).map (mapRingHom φ) = w632723 (u.map (mapRingHom φ)) := by
  ext1 j
  simp [w569746, coeff_map, derivative_map]

lemma w918333 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (w885033 G u).map (mapRingHom φ) = w885033 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [w885033, w312041, Polynomial.map_sub, Polynomial.map_mul, w401813, ← derivative_map]

lemma w596802 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (w799082 e : R[X][X]).map (mapRingHom φ) = w799082 e := by
  simp [w799082]

lemma w050364 {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma w363821 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (w343343 a N G).map φ = w343343 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, w343343]
  rw [← w688847]
  erw [w050364]
  simp only [w918333, w596802, Polynomial.map_neg, Polynomial.map_mul]

lemma w832300 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (w477402 a N G).map φ = w477402 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, w477402]
  rw [← w688847]
  erw [w050364]
  simp only [w596802, Polynomial.map_mul, derivative_map]

def w868618 (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => w112503 u (w554553 A T k)) (fun k => w112503 w (w554553 A' T' k))

def w008148 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  v997145 A T fun k => v (Fin.castAdd _ k)

def w531684 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  v997145 A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma w822724 {u : R[X][X]} (w : R[X][X]) (hu : w759515 A T u) :
    w008148 A T A' T' (w868618 A T A' T' u w) = u := by
  simp only [w008148, w868618, Fin.addCases_left]
  exact w864014 hu

lemma w065823 (u : R[X][X]) {w : R[X][X]} (hw : w759515 A' T' w) :
    w531684 A T A' T' (w868618 A T A' T' u w) = w := by
  simp only [w531684, w868618, Fin.addCases_right]
  exact w864014 hw

lemma w931327 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w868618 A T A' T' (w008148 A T A' T' v) (w531684 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [w868618, w008148, w531684, w776235]

lemma w286436 (c : R) (u w : R[X][X]) :
    c • w868618 A T A' T' u w = w868618 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [w868618, w372019]

lemma w072910 : w868618 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [w868618, w750618]

lemma w768331 {u w u' w' : R[X][X]} (hu : w759515 A T u) (hw : w759515 A' T' w) (hu' : w759515 A T u')
    (hw' : w759515 A' T' w') (h : w868618 A T A' T' u w = w868618 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← w822724 w hu, h, w822724 w' hu'],
    by rw [← w065823 u hw, h, w065823 u' hw']⟩

lemma w067150 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w759515 A T (w008148 A T A' T' v) :=
  w952224 _ _ _

lemma w891795 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w759515 A' T' (w531684 A T A' T' v) :=
  w952224 _ _ _

end Pair

lemma w034292 (a N : ℕ) (G : R[X][X]) (v : Fin (w561450 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (w343343 a N G).mulVec v o = w112503 (w885033 G (w008148 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * w531684 (N - 1) (a * N) (2 * N) (2 * a * N) v) (w554553 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), w343343 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [w343343, Fin.addCases_left, Fin.addCases_right, w008148, w531684, v997145, w653942,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, w296055, w393078]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [w372019, mul_comm]
  · rw [mul_left_comm G, w471993, w471993, w372019]
    ring

lemma w436606 (a N : ℕ) (G : R[X][X]) (v : Fin (w843190 a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (w477402 a N G).mulVec v o = w112503 (w008148 (N - 1) (a * N) (N - 1) (a * N) v * G +
      w531684 (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (w554553 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), w477402 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [w477402, Fin.addCases_left, Fin.addCases_right, w008148, w531684, v997145, Finset.sum_mul,
    mul_assoc, w296055, w393078]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [w372019, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma w580035 (G u w : K[X][X]) : w063382 G u w ↔ w885033 G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma w419024 (hG : w759515 N (a * N) G) {u w : K[X][X]} (hu : w759515 (N - 1) (a * N) u)
    (hw : w759515 (2 * N) (2 * a * N) w) : w759515 (3 * N) (3 * a * N) (w885033 G u - G * w) := by
  have hg := hG.v367928
  have w112793 := hG.w632723
  have hgt := hg.w632723
  have hdu : w759515 (2 * N) (2 * a * N) (w312041 G u) :=
    ((hg.mul hu.w632723).mono (by omega) (le_of_eq (by ring))).v121055
      ((w112793.mul hu.v367928).mono (by omega) (le_of_eq (by ring)))
  have w375690 : w759515 (2 * N) (2 * a * N) (w312041 G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).v121055
      ((w112793.mul hg.v367928).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).v121055
    ((hu.mul w375690).mono (by omega) (le_of_eq (by ring)))).v121055 ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma w434702 (hG : w759515 N (a * N) G) {x y : K[X][X]} (hx : w759515 (N - 1) (a * N) x)
    (hy : w759515 (N - 1) (a * N) y) : w759515 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.v367928).mono (by omega) (le_of_eq (by ring)))

lemma w401432 (hG : w759515 N (a * N) G) (v : Fin (w561450 a N) → K) :
    (w343343 a N G).mulVec v = 0 ↔ w063382 G (w008148 (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (w531684 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [w580035]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := w067150 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := w891795 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := w419024 hG hu hw
    refine w151049 hP fun o => ?_
    rw [← w034292, h, Pi.zero_apply]
  · intro h
    funext o
    rw [w034292, sub_eq_zero.mpr h, w750618, Pi.zero_apply]

lemma w485305 (hG : w759515 N (a * N) G) (v : Fin (w843190 a N) → K) :
    (w477402 a N G).mulVec v = 0 ↔ w008148 (N - 1) (a * N) (N - 1) (a * N) v * G +
      w531684 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine w151049 (w434702 hG (w067150 (A' := N - 1) (T' := a * N) v)
      (w891795 (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← w436606, h, Pi.zero_apply]
  · intro h
    funext o
    rw [w436606, h, w750618, Pi.zero_apply]

lemma w863694 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma w919326 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have w217862 : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono w217862
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma w029523 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem w560150 : w694986 := by
  intro a N R _ G K _ φ hN hG
  rw [w363821, w832300]
  have : FiniteDimensional K (Fin (w561450 a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (w843190 a N) → K) := inferInstance
  have w331445 : ∀ v, v ∈ LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin ↔
      w063382 (G.map (mapRingHom φ)) (w008148 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (w531684 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, w401432 hG]
  have w819997 : ∀ v, v ∈ LinearMap.ker (w477402 a N (G.map (mapRingHom φ))).mulVecLin ↔
      w008148 (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        w531684 (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, w485305 hG]
  have w926849 : (w343343 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin) = w561450 a N :=
    w863694 _
  have w690629 : (w477402 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (w477402 a N (G.map (mapRingHom φ))).mulVecLin) = w843190 a N :=
    w863694 _
  have hg : w759515 (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.v367928
  have hg0 : (w868618 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (w561450 a N) → K) ∈ LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (w331445 _).mpr ?_
    rw [w822724 _ hg, w065823 _ w404864, w580035, w801523, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR w713276 => ?_, fun H => ?_, fun x y hx hy hxy w713276 => ?_⟩
  · have hle : LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(w868618 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (w561450 a N) → K)} := by
      intro v w573381
      rw [w331445] at w573381
      obtain ⟨hw0, c, hc⟩ := H _ _ (w067150 (A' := 2 * N) (T' := 2 * a * N) v)
        (w891795 (A := N - 1) (T := a * N) v) w573381
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (w561450 a N) → K)).mpr ⟨c, ?_⟩
      have e := w931327 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← w286436] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(w868618 (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (w561450 a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have w860464 : Module.finrank K (LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (w868618 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (w561450 a N) → K) ∈
        LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (w331445 _).mpr ?_
      rw [w822724 _ hu, w065823 _ hw]
      exact hR
    have hli : LinearIndependent K ![(w868618 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (w561450 a N) → K),
        w868618 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (w768331 hg w404864 w404864 w404864 (h0.trans w072910.symm)).1
      · change c • w868618 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          w868618 (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [w286436, mul_zero] at hc
        have huw := w768331 (hg.v338785 c) w404864 hu hw hc
        rcases w713276 with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := w919326 (V := Fin (w561450 a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (w343343 a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (w477402 a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v w573381
      rw [w819997] at w573381
      obtain ⟨hx0, hy0⟩ := H _ _ (w067150 (A' := N - 1) (T' := a * N) v)
        (w891795 (A := N - 1) (T := a * N) v) w573381
      have hv' := w931327 (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, w072910] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at w690629
    omega
  · have w573381 : (w868618 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (w843190 a N) → K) ∈
        LinearMap.ker (w477402 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (w819997 _).mpr ?_
      rw [w822724 _ hx, w065823 _ hy]
      exact hxy
    have w961853 : (w868618 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (w843190 a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := w768331 hx hy w404864 w404864 (h0.trans w072910.symm)
      rcases w713276 with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := w029523 (V := Fin (w843190 a N) → K) _ w573381 w961853
    have w860464 : 1 ≤ Module.finrank K (LinearMap.ker (w477402 a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end w439130.D
