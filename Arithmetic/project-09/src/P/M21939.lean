import P.M55803

noncomputable section

namespace w439130.w824234

open MvPolynomial Module V.w052580

namespace w119245

variable {K : Type} [Field K] [CharZero K]

def v547350 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def w751957 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem v593663 (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem v358402 {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem w236733 {y : K} (h : y ∈ A) : v547350 A q y :=
  ⟨1, v593663 q, by simpa using h⟩

theorem v547350.mul {y y' : K} (h : v547350 A q y) (h' : v547350 A q y') : v547350 A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', w516074⟩ := h'
  refine ⟨s * s', v358402 hs hs', ?_⟩
  have := A.mul_mem hsy w516074
  push_cast
  convert this using 1
  ring

theorem w240267 {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, v547350 A q (y i)) :
    v547350 A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (w236733 A.one_mem) h

theorem w799404 {L : Submodule A K} {y : K} (h : y ∈ L) : w751957 A q L y :=
  ⟨1, v593663 q, by simpa using h⟩

theorem w751957.add {L : Submodule A K} {y y' : K} (h : w751957 A q L y)
    (h' : w751957 A q L y') : w751957 A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', w516074⟩ := h'
  refine ⟨s * s', v358402 hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s w516074)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem w751957.mul {L : Submodule A K} {c y : K} (hc : v547350 A q c) (h : w751957 A q L y) :
    w751957 A q L (c * y) := by
  obtain ⟨s, hs, w890153⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', v358402 hs hs', ?_⟩
  have := L.smul_mem (⟨_, w890153⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem w913194 {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, w751957 A q L (y i)) : w751957 A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (w799404 L.zero_mem) h

theorem w696872 (L : Submodule A K) (y : K) (h : ∀ q, w751957 A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have w513829 : J = ⊤ := by
    by_contra w513829
    obtain ⟨m, hm, w812727⟩ := Ideal.exists_le_maximal J w513829
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (w812727 (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := w513829 ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem w283233 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm w895458 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ w895458 (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem w527573 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : v547350 _ q z) :
    ∃ c : ι → K, (∀ j, v547350 _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, w240261⟩ := hz
  obtain ⟨c, hc, hD⟩ := w283233 u w240261
  obtain ⟨c', hc', hD'⟩ := w283233 u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, v358402 hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ w240261 (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem w067989 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    v882934 δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * v882934 δ fun a => u (J a) := by
  unfold v882934
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem w053766 {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, v547350 _ q (c a))
    (hz : ∀ a e i, v547350 _ q (z a e i)) :
    w751957 _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, v882934 δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, v882934 δ (z a e)) := by
  refine w913194 _ _ fun a _ => w751957.mul (hc a) ?_
  choose C hC hCD using fun e i => w527573 u (hz a e i)
  have w354342 : ∀ e, v882934 δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * v882934 δ fun i => u (J i) :=
    fun e => w067989 δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [w354342]
  rw [Finset.prod_univ_sum]
  refine w913194 _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact w751957.mul (w240267 _ _ fun e _ => w240267 _ _ fun i _ => hC e i (I e i))
    (w799404 (Submodule.subset_span ⟨I, rfl⟩))

end w119245

end w439130.w824234
