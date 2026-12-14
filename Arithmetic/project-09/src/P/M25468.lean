import P.M21939

noncomputable section

namespace w439130.w824234

open MvPolynomial Module V.w052580

namespace w119245

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def v489398 {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : w187923 ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => w172914 ℚ n (z a e) : w187923 ℚ K n m)

theorem w876761 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : w187923 ℚ K n m →ₗ[K] K)
    (w000881 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => w172914 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (v489398 c z) = ∑ a, c a * ∏ e, v882934 δ (z a e) := by
  simp [v489398, map_sum, map_smul, w000881, v882934]

theorem w030700 (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, v882934 δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, v882934 δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose w476996 w808970 using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => w476996 a e i, fun a => (c a).2, fun a e i => (w476996 a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w808970 a, Algebra.smul_def]
  rfl

open Classical in
def v812463 {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem w410467 {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : v812463 η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [v812463]
  · by_cases h : η i = 0 <;> simp [v812463, h]

theorem w133746 {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (v812463 η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [v812463, h]⟩

def w009248 {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    v827334 ℚ K where
  M := N
  x := v812463 η
  x_zero := by simp [v812463]
  x_ne := w410467 η
  w501751 := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact w133746 η i

theorem w340495 (w000881 : w892421) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, v882934 δ fun a => z e a}) :
    ∃ (ev : w187923 ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → w187923 ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => w172914 ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        w818004 ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => w030700 δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, w665450⟩ := w000881 ℚ K n m δ
  have hω : ∀ i, ev (v489398 (c i) (z i)) = f i := fun i => (w876761 δ ev w665450 _ _).trans (hf i).symm
  refine ⟨ev, fun i => v489398 (c i) (z i), w665450, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    w030700 δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (w876761 δ ev w665450 c' z').symm))⟩

omit [CharZero K] in
theorem w089726 {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * v812463 η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * v812463 η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (w410467 η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem w104705 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : w187923 ℚ K n m →ₗ[K] K)
    (w665450 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => w172914 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : w187923 ℚ K n m}
    (h : w818004 ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, v882934 δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (w876761 δ ev w665450 c z)⟩

def w884432 {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem w615148 (Y : v827334 ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.w667821 b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.w461946 b₁ (w884432 hle q)) : v547350 B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem w215646 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : w187923 ℚ K n m →ₗ[K] K)
    (w665450 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => w172914 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : v827334 ℚ K) (ω : w187923 ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.w667821 b)), w818004 ℚ n m (Y.w461946 b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.w667821 b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, v882934 δ fun a => x (I e a) / x b) := by
  refine w696872 _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', w399353⟩ := w104705 δ ev w665450 (hY b₁ (w884432 hle q'))
  rw [w399353]
  exact w053766 δ (fun j => x j / x b) q' c' z'
    (fun a => w615148 Y b₁ hle q' (hc' a))
    fun a e' j => w615148 Y b₁ hle q' (hz' a e' j)

end w119245

open w119245 in
theorem w372815 : w119245 := by
  intro w000881 w245098 K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, w665450, hω, w107972⟩ := w340495 w000881 δ f hreg
  obtain ⟨Y, hY⟩ := w245098 ℚ K n m (n + 1) ω ⟨w009248 η hη⟩ w107972
  obtain ⟨M, x, e, he, he0, w288221, hx⟩ := w089726 Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, w288221, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [v812463]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [v812463, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine w215646 δ ev w665450 Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (w410467 η d₁)

end w439130.w824234
