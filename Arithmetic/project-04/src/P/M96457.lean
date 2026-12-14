import P.M72138
import P.M68862

noncomputable section

namespace w439130.w680124

open IntermediateField Module v518328

theorem w732596 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have w639332 : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 w639332)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : w379801 M)

abbrev w116844 : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem w427572 (δ : Derivation ℚ X.K X.K) : ∀ a ∈ w116844 X, δ a = 0 :=
  fun _ ha => w909998 δ (mem_algebraicClosure_iff.1 ha)

def w688958 (δ : Derivation ℚ X.K X.K) : Derivation (w116844 X) X.K X.K :=
  w890036 _ δ (w427572 X δ)

@[simp]
theorem w789359 (δ : Derivation ℚ X.K X.K) (a : X.K) : w688958 X δ a = δ a := rfl

theorem w278848 (a : X.K) (ha : IsAlgebraic (w116844 X) a) :
    a ∈ (⊥ : IntermediateField (w116844 X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem w129545 {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (w116844 X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (w116844 X)).1 hz

theorem w708414 : (⊤ : IntermediateField (w116844 X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (w116844 X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (w116844 X) (Set.range X.x)) hy

theorem w012493 {O : ValuationSubring X.K}
    (hk : ∀ c : w116844 X, algebraMap (w116844 X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : w116844 X)

theorem w343516 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : w116844 X) : algebraMap (w116844 X) X.K c ∈ O :=
  w630803 O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem w752913 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : w991730 (fun i => w688958 X (X.D i)) m g) : w402975.v703907 X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (w392586 X hn hO) (w343516 X hO.1)
  have hj : w402975.v882934 X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => w688958 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : w402975.v882934 X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem w630245 (hn : 0 < X.n) (hG : w824234.w206673 X.K) : w285776 (w116844 X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have w592256 := hind.transcendental ⟨0, hn⟩
  have w029106 : f 0 ≠ 0 := fun h0 => w592256 (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => w732596 fun O hO => by
        have h := hf i O hO
        have w181343 : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, w824234.v882934 X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [w181343] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply w592256
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with w080598
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := w698588 X.D z
  have w513829 : J.det ≠ 0 := w161444 X.D hz
  have hreg : ∀ i, w991730 (fun l => w688958 X (v757872 X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, w824234.v882934 X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => w688958 X (v757872 X.D z i) (u j)).det := by
      intro u
      have h1 := w214282 X.D z (fun a => (u a : X.K))
      have h2 : w824234.v882934 X.D (fun a => (u a : X.K)) = (w698588 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (w698588 (v757872 X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ w513829, one_mul]
    obtain ⟨a, ha, u, hu⟩ := w137206 O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => w688958 X (v757872 X.D z i) (u j)).det) hm _ hψ
      (hf i O (w012493 X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ w513829)]
  refine ⟨w708414 X, X.n, z, fun l => w688958 X (v757872 X.D z l), m, f 0 / J.det ^ m,
    w129545 X hz, w263368 X.D hz, hm,
    div_ne_zero w029106 (pow_ne_zero _ w513829), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [w080598]
    field_simp
  rw [this]
  exact hreg _

def w945955 : Fin X.n → Derivation (w116844 X) X.K X.K := fun i => w688958 X (X.D i)

theorem w200170 : (Matrix.of fun i j => w945955 X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [w945955, X.dual, Matrix.one_apply]

theorem w306074 {m : ℕ} (h : adjoin (w116844 X) {a | ∃ g g', w991730 (w945955 X) m g ∧
    w991730 (w945955 X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, w991730 (w945955 X) m (g i)) ∧
      (∀ i, w991730 (w945955 X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', w991730 (w945955 X) m g ∧ w991730 (w945955 X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (w116844 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (w116844 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := w116844 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (w129545 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (w116844 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => w082701 (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem w309401 : w498463 := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (w116844 X) X.K (X.x ∘ X.T) (w945955 X) (w278848 X) (w630245 X hn hG)
    (w129545 X X.basis) (w200170 X)
  obtain ⟨g, g', hg, hg', hind⟩ := w306074 X hgen
  have w713276 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, w402975.v703907 X (m₀ X.n) (g i) := fun i =>
    w752913 X hn (hm₀ _) (w713276 i).1 (hg i)
  have hr' : ∀ i, w402975.v703907 X (m₀ X.n) (g' i) := fun i =>
    w752913 X hn (hm₀ _) (w713276 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, w402975.v703907 X (m₀ X.n) (a j)) →
      w402975.v703907 X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using w402975.v703907.v227210 (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (w713276 j).2]
      · simp
    rw [this]
    exact hind

end w439130.w680124
