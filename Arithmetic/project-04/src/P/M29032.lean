import P.M98322
import P.M19806

noncomputable section

open Metric Set Filter Topology MvPolynomial

namespace w439130.w772194.v795747.w987984

def w851007 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R) :
    Derivation ℂ (MvPolynomial (Fin N) ℂ) (MvPolynomial (Fin N) ℂ) :=
  ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) • pderiv l

theorem w226191 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R)
    (P : MvPolynomial (Fin N) ℂ) :
    w851007 σ c P = ∑ l, (∑ i, MvPolynomial.C (c i) * σ i l) * pderiv l P := by
  simp [w851007]

theorem w002367 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R)
    (P : MvPolynomial (Fin N) ℂ) (z : v506607 N) :
    eval z (w851007 σ c P) = w466165 P z ⬝ᵥ v279246 σ z c := by
  simp only [w226191, map_sum, map_mul, eval_C, w466165, v279246, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem w302005 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : v506607 R) (P : MvPolynomial (Fin N) ℂ) (z : v506607 N) :
    eval z (w851007 σ c P) = ∑ i, c i * eval z (∑ j, σ i j * pderiv j P) := by
  simp only [w226191, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w079593 {N : ℕ} {g : ℂ → v506607 N} {V : v506607 N} {t : ℂ} (hg : HasDerivAt g V t)
    (P : MvPolynomial (Fin N) ℂ) : HasDerivAt (fun s => eval (g s) P) (w466165 P (g t) ⬝ᵥ V) t := by
  obtain ⟨L, hL, w980278⟩ := w503190.w028205 P (g t)
  have h := hL.hasFDerivAt.comp_hasDerivAt t hg
  rw [w980278] at h
  exact h

private theorem w262305 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R)
    {g : ℂ → v506607 N} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ t ∈ U, HasDerivAt g (v279246 σ (g t) c) t)
    (k : ℕ) : ∀ (P : MvPolynomial (Fin N) ℂ), ∀ t ∈ U,
      iteratedDeriv k (fun s => eval (g s) P) t = eval (g t) ((w851007 σ c)^[k] P) := by
  induction k with
  | zero => intro P t _; simp
  | succ k ih =>
    intro P t ht
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (w851007 σ c P) t ht]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hU.mem_nhds ht] with s hs
    rw [(w079593 (hg s hs) P).deriv, w002367]

private theorem w901148 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R)
    {g : ℂ → v506607 N} (hg : ∀ t ∈ ball (0 : ℂ) 3, HasDerivAt g (v279246 σ (g t) c) t)
    (P : MvPolynomial (Fin N) ℂ) {a b : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball 0 3) (hb : b ∈ ball a r)
    (h : ∀ k, eval (g a) ((w851007 σ c)^[k] P) = 0) : eval (g b) P = 0 := by
  have ha : a ∈ ball (0 : ℂ) 3 := hsub (mem_ball_self (pos_of_mem_ball hb))
  have hd : DifferentiableOn ℂ (fun s => eval (g s) P) (ball a r) := fun s hs =>
    (w079593 (hg s (hsub hs)) P).differentiableAt.differentiableWithinAt
  rw [← Complex.taylorSeries_eq_on_ball' hb hd]
  simp [w262305 σ c isOpen_ball hg _ P a ha, h]

private theorem w285311 (hC : w889430) {N n : ℕ} (C : Cone N n) {P : MvPolynomial (Fin N) ℂ}
    (hP : ∀ z ∈ C.w715738, eval z P = 0) {z : v506607 N} (hz : z ∈ C.w715738) {V : v506607 N} (hV : C.v864413 z V) :
    w466165 P z ⬝ᵥ V = 0 := by
  obtain ⟨w269974, ⟨V₀, hframe⟩, w477261, w484628, -⟩ := (hC N n C).2.2 z hz
  obtain ⟨L, hL, w980278⟩ := w503190.w028205 P z
  obtain ⟨χ, hχ, w560890, w000881⟩ := w484628 V₀ hframe
  have w549795 : χ 0 = z := by simpa [w926074] using congrFun w560890 0
  have w441061 : ∀ a, L ((Fin.cons z V₀ : Fin (n + 1) → v506607 N) a) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · have h1 : HasDerivAt (fun s : ℂ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
      have hd : HasDerivAt (fun s : ℂ => eval (s • z) P) (L z) 1 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℂ) h1 (by simp)
      have w579418 : (fun s : ℂ => eval (s • z) P) =ᶠ[𝓝 1] fun _ => 0 := by
        filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
        exact hP _ (w269974 s hs).1
      simpa using hd.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq w579418)
    · have hj : fderiv ℂ χ 0 (w984732 j) = V₀ j := by simpa [w926074] using congrFun w560890 j.succ
      have h1 : HasDerivAt (fun s : ℂ => s • (w984732 j : v506607 n)) (w984732 j) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (w984732 j : v506607 n)
      have h2 : HasDerivAt (fun s : ℂ => χ (s • w984732 j)) (fderiv ℂ χ 0 (w984732 j)) 0 :=
        hχ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
      have hd : HasDerivAt (fun s : ℂ => eval (χ (s    • w984732 j)) P) (L (fderiv ℂ χ 0 (w984732 j))) 0 :=
        hL.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)   h2 (by simp [w549795])
      have ht : Tendsto (fun s : ℂ => s • (w984732 j : v506607 n)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℂ => s • (w984732 j : v506607 n) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0
      have w579418 : (fun s : ℂ => eval (χ (s • w984732 j)) P) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ht.eventually w000881] with s hs
        exact hP _ hs.1
      have := hd.unique ((hasDerivAt_const (0 : ℂ) (0  : ℂ)).congr_of_eventuallyEq w579418)
      simpa [hj] using this
  have hle : Submodule.span ℂ (Set.range (Fin.cons z V₀ : Fin (n + 1) → v506607 N)) ≤
      LinearMap.ker (L : v506607 N →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact w441061 a
  rw [← w980278]
  exact hle (w477261 _ hframe V hV)

private theorem w882365 (hC : w889430) {N n : ℕ} (C : Pair N n) (c : v506607 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : ∀ z ∈ C.w715738, eval z P = 0) :
    ∀ z ∈ C.w715738, eval z (w851007 C.field c P) = 0 := fun z hz => by
  rw [w002367]
  exact w285311 hC C.toCone hP hz ((C.fibre z hz).1 c)

private theorem w745038 (hC : w889430) {N n : ℕ} (C : Pair N n) (c : v506607 C.R) (k : ℕ) :
    ∀ {P : MvPolynomial (Fin N) ℂ}, (∀ z ∈ C.w715738, eval z P = 0) →
      ∀ z ∈ C.w715738, eval z ((w851007 C.field c)^[k] P) = 0 := by
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    exact ih (w882365 hC C c hP)

theorem w184372 (hC : w889430) {N n : ℕ} (C : Pair N n) (c : v506607 C.R) (g : ℂ → v506607 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (v279246 C.field (g t) c) t) (h0 : g 0 ∈ C.w715738) :
    g 1 ∈ insert 0 C.w715738 := by
  by_cases h1 : g 1 = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, fun j => ?_⟩)
  have hmem : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  exact w901148 C.field c hg _ subset_rfl hmem fun k =>
    w745038 hC C c k (fun z hz => hz.2 j) _ h0

private def w316280 {N n : ℕ} (C : Pair N n) : Set (MvPolynomial (Fin N) ℂ) :=
  {P | ∃ Q ∈ Ideal.span (Set.range C.w512112), ∀ z ∈ C.w715738, eval z P = eval z Q}

private theorem w953634 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.w512112)) : Q ∈ w316280 C :=
  ⟨Q, hQ, fun _ _ => rfl⟩

private theorem w765725 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ w316280 C) (h : ∀ z ∈ C.w715738, eval z P' = eval z P) : P' ∈ w316280 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨Q, hQ, fun z hz => (h z hz).trans (hPQ z hz)⟩

private theorem w525973 {N n : ℕ} {C : Pair N n} {P P' : MvPolynomial (Fin N) ℂ}
    (hP : P ∈ w316280 C) (hP' : P' ∈ w316280 C) : P + P' ∈ w316280 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  obtain ⟨Q', hQ', hPQ'⟩ := hP'
  exact ⟨Q + Q', add_mem hQ hQ', fun z hz => by simp [hPQ z hz, hPQ' z hz]⟩

private theorem w529441 {N n : ℕ} {C : Pair N n} (A : MvPolynomial (Fin N) ℂ)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ w316280 C) : A * P ∈ w316280 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  exact ⟨A * Q, Ideal.mul_mem_left _ A hQ, fun z hz => by simp [hPQ z hz]⟩

private theorem w114253 {N n : ℕ} (C : Pair N n) (c : v506607 C.R) (l : Fin C.s) :
    w851007 C.field c (C.w512112 l) ∈ w316280 C := by
  choose A hA using fun i => C.w990904 i l
  refine w765725 (P := ∑ i, MvPolynomial.C (c i) * ∑ l', A i l' * C.w512112 l')
    (w953634 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l' _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l', rfl⟩)))) fun z hz => ?_
  rw [w302005, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i z hz, map_mul, eval_C]

private theorem w323910 {N n : ℕ} (C : Pair N n) (c : v506607 C.R)
    {Q : MvPolynomial (Fin N) ℂ} (hQ : Q ∈ Ideal.span (Set.range C.w512112)) :
    w851007 C.field c Q ∈ w316280 C := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact w114253 C c l
  | zero => simpa using w953634 (Ideal.zero_mem _)
  | add x y _ _ hx hy => simpa using w525973 hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact w525973 (w529441 a ih)
      (w953634 (Ideal.mul_mem_right _ _ hx))

private theorem w192931 {N n : ℕ} (hC : w889430) (C : Pair N n) (c : v506607 C.R)
    {P : MvPolynomial (Fin N) ℂ} (hP : P ∈ w316280 C) : w851007 C.field c P ∈ w316280 C := by
  obtain ⟨Q, hQ, hPQ⟩ := hP
  have hsplit : w851007 C.field c P = w851007 C.field c (P - Q) + w851007 C.field c Q := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine w525973 (w765725 (w953634 (Ideal.zero_mem _))
    fun z hz => ?_) (w323910 C c hQ)
  rw [w882365 hC C c (fun w hw => by simp [hPQ w hw]) z hz, map_zero]

private theorem w008695 {N n : ℕ} {C : Pair N n} {Q : MvPolynomial (Fin N) ℂ}
    (hQ : Q ∈ Ideal.span (Set.range C.w512112)) {z : v506607 N} (hz : ∀ l, eval z (C.w512112 l) = 0) : eval z Q = 0 := by
  have hle : Ideal.span (Set.range C.w512112) ≤ RingHom.ker (eval z) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hz l
  exact hle hQ

theorem w714591 (hC : w889430) {N n : ℕ} (C : Pair N n) (c : v506607 C.R) (g : ℂ → v506607 N)
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 3, HasDerivAt g (v279246 C.field (g t) c) t) (h0 : g 0 ∈ C.v668078) :
    g 1 ∈ insert 0 C.v668078 := by
  rcases Set.mem_insert_iff.mp (w184372 hC C c g hg h0.1) with h1 | h1
  · exact Set.mem_insert_iff.mpr (Or.inl h1)
  refine Set.mem_insert_iff.mpr (Or.inr ⟨h1, ?_⟩)
  by_contra hb
  simp only [not_exists, ne_eq, not_not] at hb
  obtain ⟨l, hl⟩ := h0.2
  apply hl
  have hsub : ball (1 : ℂ) 2 ⊆ ball 0 3 := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le t 1
    rw [norm_one] at this
    linarith
  have hmem : (0 : ℂ) ∈ ball (1 : ℂ) 2 := by rw [mem_ball, dist_comm, dist_zero_right, norm_one]; norm_num
  have w453135 : ∀ k, (w851007 C.field c)^[k] (C.w512112 l) ∈ w316280 C := by
    intro k
    induction k with
    | zero => exact w953634 (Ideal.subset_span ⟨l, rfl⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact w192931 hC C c ih
  refine w901148 C.field c hg (C.w512112 l) hsub hmem fun k => ?_
  obtain ⟨Q, hQ, hPQ⟩ := w453135 k
  rw [hPQ _ h1, w008695 hQ hb]

end w439130.w772194.v795747.w987984
