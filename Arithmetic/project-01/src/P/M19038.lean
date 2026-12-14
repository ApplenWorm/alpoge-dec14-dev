module
public import P.M35330
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w888031

open MvPolynomial w439130.V.w618655 w439130.w611278.w960669.w827218

section w991617
variable {σ τ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := (w951798 σ σ g g 0 0).2.1

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w191211 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m h

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 h

theorem w996726 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w903527 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) : v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w459499 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w951798 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem w069882 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : w596923 g p) (h : g ≤ g') :
    w596923 g' p :=
  ⟨hp.1.trans h, fun k => w586498 h (hp.2 k)⟩

theorem w599319 {g : ℕ} {a : MvPolynomial σ ℤ} (h : v992012 g a) : w596923 g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact w231464 g

theorem w878092 {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    w596923 g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using w586498 hg (w480969 (w721313 (σ := σ) i))
  · simpa using w191211 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact w231464 g

theorem w113725 (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end w991617

variable {n : ℕ}

theorem w951486 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : v992012 g P) : v992012 (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine w459499 hP _ fun i => ?_
  have h1 : v992012 (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := w586498 (by omega) (w721313 i)
  have h2 : v992012 (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    w248387 (w191211 _ (by simpa using hc i)) (w586498 hg (w721313 0))
  have h3 := w996726 h1 h2
  rwa [← two_mul] at h3

theorem w495315 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : w596923 g p) :
    w596923 (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact w951486 hg c hc (hp.2 k)⟩

theorem w329512 (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, w120594 c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, w451783 c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem w839241 {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [w594053]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem w765690 {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem w456663 (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [w594053]
  rw [e]
  exact h.comp (w782016 (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def w176561 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem w449728 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : w382262 (w176561 c ℓ) ρ θ u x = move c (w382262 ℓ ρ θ u x) := by
  funext j
  simp only [w382262, w176561, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def w293203 (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.w083519 k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def w044021 (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def v957874 (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def w498384 (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (v957874 M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem w319201 (M : v827334 s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.v080867 (M.base j) = w382262 M.ℓ ρ θ u (w223371 T w) j := by
  have hΔ := w765690 M.indep M.ne_zero.2.2.1
  rw [v827334.v080867, M.w964081.1 j, mul_div_cancel_left₀ _ hΔ]

theorem w402937 (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (w293203 M c k).eval₂ (aeval (w382262 (w176561 c M.ℓ) ρ θ u (w223371 T w))).toRingHom M.y /
      aeval (w382262 (w176561 c M.ℓ) ρ θ u (w223371 T w)) (shift ℤ c M.Δ)) =
      v973109 M.v080867 fun j => map (Int.castRingHom ℚ) (v957874 M c j) := by
  have hΔ := w765690 M.indep M.ne_zero.2.2.1
  funext k
  rw [w449728, w153006 c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [w154884]
    simp only [w293203, Fin.addCases_left]
    rw [w261134 c hc]
    rfl
  | right j =>
    rw [w046123, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [w293203, Fin.addCases_right, Polynomial.eval₂_C]
    simp [v957874, move, w153006 c hc, w319201, hΔ]

def change (M : v827334 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : v827334 s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := w176561 c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  w083519 := w293203 M c
  eqn := w044021 M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := w498384 M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, w112245, hrel, w499321⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (w113725 s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have w870431 := w951486 hs0 c h2 hΔ
    have w745081 : ∀ j, v992012 (s + 2) (v957874 M c j) := fun j => by
      rw [v957874, sub_eq_add_neg]
      exact w996726 (w586498 (by omega) (w721313 _))
        (w480969 (w248387 (w191211 _ (h2 j)) (w721313 _)))
    refine ⟨by omega, w069882 (w495315 hs0 c h2 hF) hB, w586498 hB w870431,
      fun o => w069882 (w495315 hs0 c h2 (hnum o)) hB, fun j q => ?_,
      w586498 (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [w176561]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [w293203, w044021, Fin.addCases_left]
        exact ⟨w069882 (w495315 hs0 c h2 (w112245 k).1) hB,
          w069882 (w495315 hs0 c h2 (w112245 k).2) hB⟩
      | right j =>
        simp only [w293203, w044021, Fin.addCases_right]
        exact ⟨w599319 (w586498 (by omega) (w248387 w870431 (w721313 j))),
          w878092 (by omega) j⟩
    · simp only [w498384]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact w586498 (by omega) (w996726 (w586498 (by omega) (w721313 _))
          (w480969 (w903527 (w745081 _) _)))
      · exact w586498 (by omega) (w903527 (hrel _) _)
    · simp only [w498384]
      rw [dif_neg (by omega), w499321 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (w782016 c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [w044021, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [w044021, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (w095181 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (w782016 c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := w782016 c hc
    refine ⟨by rw [hd]; exact w095181 c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact w095181 c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, w110546, w469865⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, w110546, w095181 c w469865⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [w449728]
    exact w456663 c hc M.indep
  minimal := fun P => by
    rw [w449728, w839241, M.minimal, w329512 c hc]
  w488365 := fun o => by
    rw [w449728, w261134 c hc, w153006 c hc]
    exact M.w488365 o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [w449728, w261134 c hc, w153006 c hc]
    exact h
  w964081 := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [w293203, Fin.addCases_right, Polynomial.eval₂_C]
      rw [w449728]
      simp [w153006 c hc]
    · simp only [w293203, Fin.addCases_left]
      rw [w449728, w261134 c hc, w153006 c hc]
      exact M.w964081.2 q
  w275331 := by
    have hΔ := w765690 M.indep M.ne_zero.2.2.1
    intro k
    rw [w449728]
    induction k using Fin.addCases with
    | left k =>
      simp only [w044021, w293203, Fin.addCases_left]
      rw [w261134 c hc, w261134 c hc, w153006 c hc]
      exact M.w275331 k
    | right j =>
      simp only [w044021, w293203, Fin.addCases_right]
      simp [w153006 c hc, hΔ]
  relations := by
    rw [w402937 M c hc]
    refine w529429 _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [w498384, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [w498384, this, map_rename]
  closed := by
    rw [w402937 M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (v973109 M.v080867 _)))
    rw [w654970]
    exact M.closed
  w069986 := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.w069986 L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [w153006 c hc]
      exact h1
    · rw [w261134 c hc]
      exact h2
    · rw [w261134 c hc, w153006 c hc]
      exact h3 o

end Change

end w439130.w611278.w960669.w888031

namespace w439130.w611278.w960669

open MvPolynomial w439130.V.w618655 w439130.w611278.w960669.w888031

public theorem w935105 : w827218.w888031 := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, w055743⟩ := w308612 M.homogeneous.1 M.ne_zero.2.2.1
  have w795580 : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans w795580
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.w324033 (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(w095181 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (w782016 c hc (h.trans (map_zero _).symm)),
    w307439 M.homogeneous.1]
  exact w055743

end w439130.w611278.w960669
