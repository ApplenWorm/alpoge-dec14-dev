import Mathlib
import P.M51743

noncomputable section

namespace w403962

open Polynomial

section
variable {R : Type} [CommRing R]

def w051126 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def w896441 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def w799781 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (w051126 a N)) R := fun o c =>
  w112503
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun w144888 => w885033 G (w460232 (w484003 (N - 1) (a * N) w144888)))
      (fun w364621 => -(G * w460232 (w484003 (2 * N) (2 * a * N) w364621))) c)
    (w484003 (3 * N) (3 * a * N) o)

def w022470 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (w896441 a N)) R := fun o c =>
  w112503
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun w040329 => w460232 (w484003 (N - 1) (a * N) w040329) * G)
      (fun w093081 => w460232 (w484003 (N - 1) (a * N) w093081) * derivative G) c)
    (w484003 (2 * N) (2 * a * N) o)

theorem w050364 {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem w752174 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (w799781 a N G).map φ = w799781 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, w799781]
  rw [← w688847]
  erw [w050364]
  simp only [w918333, w359069, Polynomial.map_neg, Polynomial.map_mul]

theorem w018529 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (w022470 a N G).map φ =
      w022470 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, w022470]
  rw [← w688847]
  erw [w050364]
  simp only [w359069, Polynomial.map_mul, derivative_map]

theorem w385982 (a N : ℕ) (G : R[X][X]) (v : Fin (w051126 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (w799781 a N G).mulVec v o =
      w112503 (w885033 G (w282235 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * w471329 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (w484003 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    w799781 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [w799781, Fin.addCases_left, Fin.addCases_right, w282235, w471329,
    w620882, w653942, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    w296055, w393078, w471993, mul_left_comm G, w372019]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem w350298 (a N : ℕ) (G : R[X][X])
    (v : Fin (w896441 a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (w022470 a N G).mulVec v o =
      w112503 (w282235 (N - 1) (a * N) (N - 1) (a * N) v * G +
          w471329 (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (w484003 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    w022470 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [w022470, Fin.addCases_left, Fin.addCases_right, w282235,
    w471329, w620882, Finset.sum_mul, mul_assoc, w296055, w393078]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [w372019, mul_comm]

end

private theorem w447631 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : w290033 A T u) : w290033 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.v367928.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem w598482 (hG : w290033 N (a * N) G) {u w : K[X][X]}
    (hu : w290033 (N - 1) (a * N) u) (hw : w290033 (2 * N) (2 * a * N) w) :
    w290033 (3 * N) (3 * a * N) (w885033 G u - G * w) := by
  have hg := hG.v367928
  have hu' : w290033 (2 * N) (2 * a * N) (w009119 G u) :=
    ((hg.mul hu.w059040).mono (by omega) (by ring_nf; rfl)).v121055
      ((hG.w059040.mul hu.v367928).mono (by omega) (by ring_nf; rfl))
  have hg' : w290033 (2 * N) (2 * a * N) (w009119 G (derivative G)) :=
    ((hg.mul hg.w059040).mono (by omega) (by ring_nf; rfl)).v121055
      ((hG.w059040.mul hg.v367928).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).v121055
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).v121055
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem w088554 (hG : w290033 N (a * N) G) {x y : K[X][X]}
    (hx : w290033 (N - 1) (a * N) x) (hy : w290033 (N - 1) (a * N) y) :
    w290033 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.v367928).mono (by omega) (by ring_nf; rfl))

theorem w930253 (hG : w290033 N (a * N) G)
    (v : Fin (w051126 a N) → K) :
    (w799781 a N G).mulVec v = 0 ↔
      w957855 G (w282235 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (w471329 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine w482883 (w598482 hG (w328940 v)
      (w919928 v)) fun o => ?_
    rw [← w385982, h, Pi.zero_apply]
  · rw [w385982, sub_eq_zero.mpr h, w750618, Pi.zero_apply]

theorem w820030 (hG : w290033 N (a * N) G)
    (v : Fin (w896441 a N) → K) :
    (w022470 a N G).mulVec v = 0 ↔
      w282235 (N - 1) (a * N) (N - 1) (a * N) v * G +
        w471329 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine w482883 (w088554 hG (w328940 v)
      (w919928 v)) fun o => ?_
    rw [← w350298, h, Pi.zero_apply]
  · rw [w350298, h, w750618, Pi.zero_apply]

theorem w863694 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem w919326 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem w029523 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem w385071 :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      w290033 N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], w290033 (N - 1) (a * N) u → w290033 (2 * N) (2 * a * N) w →
        w957855 (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        w051126 a N ≤ ((w799781 a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], w290033 (N - 1) (a * N) u →
        w290033 (2 * N) (2 * a * N) w →
        w957855 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((w799781 a N G).map φ).rank + 2 ≤ w051126 a N) ∧
      ((∀ x y : K[X][X], w290033 (N - 1) (a * N) x → w290033 (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        w896441 a N ≤ ((w022470 a N G).map φ).rank) ∧
      (∀ x y : K[X][X], w290033 (N - 1) (a * N) x → w290033 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((w022470 a N G).map φ).rank < w896441 a N) := by
  intro a N R _ G K _ φ _ hG
  rw [w752174, w018529]
  set H := G.map (mapRingHom φ)
  have w926849 := w863694 (w799781 a N H)
  have w690629 := w863694 (w022470 a N H)
  have w331445 : ∀ v, v ∈ LinearMap.ker (w799781 a N H).mulVecLin ↔
      w957855 H (w282235 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (w471329 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, w930253 hG]
  have w819997 : ∀ v, v ∈ LinearMap.ker (w022470 a N H).mulVecLin ↔
      w282235 (N - 1) (a * N) (N - 1) (a * N) v * H +
        w471329 (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, w820030 hG]
  have hg := w447631 hG
  set g : Fin (w051126 a N) → K :=
    w778485 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have w559039 : g ∈ LinearMap.ker (w799781 a N H).mulVecLin := by
    refine (w331445 g).mpr ?_
    rw [w700963 _ hg, w110817 _ w457151, w957855,
      w801523, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR w713276 => ?_, fun h => ?_, fun x y hx hy hxy w713276 => ?_⟩
  · have hle : LinearMap.ker (w799781 a N H).mulVecLin ≤ K ∙ g := fun v w573381 => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (w328940 v) (w919928 v) ((w331445 v).mp w573381)
      have e := w407035 (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← w265368] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (w051126 a N) → K := w778485 (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have w573381 : p ∈ LinearMap.ker (w799781 a N H).mulVecLin :=
      (w331445 p).mpr (by rwa [w700963 _ hu, w110817 _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (w368142 hg w457151 w457151 w457151
          (h0.trans w201267.symm)).1
      · have huw := w368142 (hg.v338785 c) (w457151.v338785 c) hu hw
          ((w265368 c _ _).symm.trans hc)
        rcases w713276 with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := w919326 _ w573381 w559039 hli
    omega
  · have hbot : LinearMap.ker (w022470 a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v w573381 => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (w328940 v) (w919928 v) ((w819997 v).mp w573381)
      have e := w407035 (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, w201267] at e
      exact e.symm
    rw [hbot, finrank_bot] at w690629
    omega
  · set q : Fin (w896441 a N) → K := w778485 (N - 1) (a * N) (N - 1) (a * N) x y
    have w573381 : q ∈ LinearMap.ker (w022470 a N H).mulVecLin :=
      (w819997 q).mpr (by rwa [w700963 _ hx, w110817 _ hy])
    have w961853 : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := w368142 hx hy w457151 w457151
        (h0.trans w201267.symm)
      simp at w713276
    have := w029523 _ w573381 w961853
    omega

end w403962
