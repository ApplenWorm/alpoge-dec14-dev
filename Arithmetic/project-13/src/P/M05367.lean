import P.M89280
import P.M19092
import P.M77512

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def v288850 (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* v608917 P) :=
  B.preimage (fun τ : 𝓞 F →+* v608917 P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem w324934 {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* v608917 P} :
    τ ∈ v288850 B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem w597778 (B : Finset (Pair F)) (P : Nat.Primes) :
    (v288850 B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem w167380 (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((v288850 B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← w597778]
  have w463900 := w357961.w075803.w992336.w380607 P.2
  calc ((v288850 B P).card : ℝ) * (1 / 2) ≤ (v288850 B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem w727703 {m : ℤ} (hm : m ≠ 0) : w439130.v023688 m = Real.log (m.natAbs : ℝ) := by
  rw [w439130.v023688, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem w956097 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : w439130.v023688 (m ^ G) = G * w439130.v023688 m := by
  rw [w727703 (pow_ne_zero G hm), w727703 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem w775813 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def w824047 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem w770972 {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ w439130.v023688 m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [w727703 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map w824047, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map w824047).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem w363879 (a : 𝓞 F) (ha : a ≠ 0) :
    w212787 (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (w370835 a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ w439130.v023688 (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (w770972 hN s) (Nat.cast_nonneg _)
    _ = w370835 a := rfl

end Count

section Window
variable {A : v166225} {n : ℕ} (S : v501792 A n)

private theorem v413339 (A : v166225) : 0 < A.dim := zero_lt_one.trans_le A.w943592

private theorem w674845 (B : Finset A.w682678) (w : Nat.Primes → ℝ) {X : ℝ} (hX : w212787 w X)
    (hw : ∀ P, ((v288850 B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := w167380 B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (v413339 A).le]

private theorem w452757 {m m' : ℝ} {q q' : A.w682678 → Prop} (h : S.w953472 m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.w953472 m' q' := by
  obtain ⟨B, hB, w713750⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (v413339 A).le),
    fun P hP w982678 => hq P hP (w713750 P hP w982678)⟩

private theorem w284085 {f : A.w682678 → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.w098372 f g)
    (hg : w212787 g X) (hε : 0 < ε) : S.w953472 (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP w982678 => not_lt.1 fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : w212787 (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((v288850 (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (v288850 (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ v288850 (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (w324934.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (w674845 _ _ hX hw).trans_eq (by ring)

private theorem w703660 (pc : w281456) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : w212787 g X)
    (hε : 0 < ε) :
    S.w953472 (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine w284085 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ w354584 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold v166225.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem w458651 : w691245 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => w452757 S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      w701285 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      w298296 := fun hf hg hε => w284085 S hf hg hε
      of_prime := fun hg hε => w703660 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP w982678 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at w982678
      exact ⟨hq P hP w982678.1, hq' P hP w982678.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.w682678, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP w982678 i hi =>
      hr i hi P hP fun hPi => w982678 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold v501792.card at h1
      rwa [lt_div_iff₀ (v413339 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, w755951, w982678⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, w755951, hq P w755951 w982678⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP w982678 => not_not.1 fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((v288850 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((v288850 (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (w324934.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (v413339 A).ne'
      unfold v166225.dim
      field_simp
    have hL := w363879 u hu
    exact w674845 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := w597778 (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold v166225.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP w982678 h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := w363879 M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine w452757 S (w703660 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have w070485 : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have w462571 : w370835 (u ^ G) = G * w370835 u := by
      simp only [w370835, map_pow, w956097 w070485]
      ring
    refine ⟨w462571, ?_⟩
    have w573381 : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := v413339 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast w573381) hd.le).trans hg
    have w463900 : Real.log (P.1 : ℕ) ≤ S.w794754 := (S.hP P hP).2
    have w823810 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.w794754 :=
      (mul_le_of_le_one_left w823810 hle).trans w463900
    rw [w691912, w462571, map_pow, w775813]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

private theorem w229972 {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : w446596 φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have w573381 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [w573381]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem w777301 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : w673423 φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [v489398, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem w092809 {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (v608917 p)) (N : Matrix 𝒜 𝒜' (v608917 p)) (h : w012146 (M * N)) : w012146 M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold w012146 at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem v574524 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have w428092 := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at w428092
  rw [← w428092, h]
  simp

private def w255355 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem w331218 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (w255355 q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, v574524 h, Matrix.one_mulVec]

private theorem w516329 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    w255355 q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [w255355, Matrix.mulVec, dotProduct]

private theorem w081254 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : w255355 q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [w255355, Matrix.mulVec, dotProduct]

private theorem w600259 {A : v166225} (P : A.w682678) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.v129527} {w' : σ → 𝒜' → A.v129527} (h : w673423 φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → v608917 P.1) := by
  ext α l'
  simp [Matrix.mul_apply, w777301 h hL α l', map_sum]

theorem w197708 : w280427 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w847536, -, -, -, -, -, -, w479898, w975856, w725063, -, -, w346569,
    w607907, -, w546358, -, -, -, -⟩ := w439130.E.w730737
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have w418967 : ∀ (g : w354531) (x : A.M.F), A.w420401 P (g • x) = g • A.w420401 P x :=
    fun g x => v166225.w925127 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (w546358 _ Z E p' p hE hp')
    have h2 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
      simpa using (v166225.w586893 P).dist_le_mul y' y
    linarith [dist_triangle (A.w420401 P y') (A.w420401 P y) (S.v749107 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.w420401 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.w420401 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [v166225.w817772, hc.w515110.smul _ _ _ _ hE.1 hF, w903466.v039638]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.w420401 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.w420401 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.w420401 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.w515110.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := w933315 (A.w420401 P y) (A.w420401 P y') u v
    linarith [dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' w512847 hoff w275348
    obtain ⟨L, R, w646408, hL⟩ := w229972 w275348.1
    have hW := w600259 P w275348 hL
    have hF' : w999350 P w' := by
      refine w092809 _ (R.map (Int.cast : ℤ → v608917 P.1)) ?_
      rw [hW, Matrix.mul_assoc, v574524 w646408, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' w745764 => ?_⟩
    have hq : ∀ ω, w255355 _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (v987712 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [w516329]
      ext β
      simp [v987712, hL]
    have h1 := w725063 _ Z' E' (p - p') (v987712 φ Z') (w255355 _ L) w745764 (w331218 _ w646408) hq
    have h2 := w479898 _ _ _ _ _ _ h1 (w607907 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := w975856 _ _ _ _ h2 (fun α => (w512847 α).w205776 g) g⁻¹
    have w518767 : w060389 g⁻¹ (w060389 g Z) = Z := by
      rw [← w847536, inv_mul_cancel]
      rfl
    rw [w518767] at h3
    have h4 : dist (A.w420401 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => w255355 _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact w081254 _ L _ α
    have w266882 : (fun α => w080701.w205776 g (w080701.w205776 g⁻¹
        (fun ω => w255355 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => w255355 _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => w255355 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : w080701.w369767 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [w081254] using h1.1
    change dist (A.w420401 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.w515110.pull E' L _ a w745764.1 hU hF, ← hΦ, ← w266882, ← hc.w515110.w163620 _ _ a g h3.1 hF,
      w418967, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' w512847 ⟨E₀, w636585⟩ hoff w275348 hs
    obtain ⟨L, R, w646408, hL⟩ := w229972 w275348.1
    have hW := w600259 P w275348 hL
    have hF' : w999350 P w' := w092809 _ (L.map (Int.cast : ℤ → v608917 P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' w745764 => ?_⟩
    have hq : ∀ ω, w255355 _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (v987712 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [w516329]
      ext β
      simp [v987712, hL]
    have h1 := w725063 _ Z E₀ p (v987712 φ Z) (w255355 _ L) w636585 (w331218 _ w646408) hq
    have h2 := w975856 _ _ _ _ h1 (fun β => (w080701.Loc.v361912 w512847).comp fun v => φ v β) g
    have h3 := w479898 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => w255355 _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact w081254 _ L _ α
    have hU : w080701.w369767 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [w081254] using h1.1
    have w623877 : dist (A.w420401 P (g • y))
        (S.ξ P.1 (fun α => w080701.w205776 g fun ω => w255355 _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.w515110.w163620 _ _ a g h1.1 hF', hΦ, hc.w515110.pull E₀ L _ a w636585.1 hU hF', ← hW, w418967,
        _root_.dist_smul]
      exact hR E₀ w636585
    have w245098 := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 w745764.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg w745764.2
    have w463900 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.w794754 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(w080701.H fun ω =>
        w080701.w205776 g (fun ω => w255355 _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.w794754)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := w346569 _ Z' _ E' (p + p') p'' h3 w745764 hs α
      have w911673 := mul_le_mul_of_nonneg_left w463900 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have w522194 := w245098.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.w420401 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add w623877 w522194
      _ = _ := by
        rw [v501792.w176568]
        ring

end w439130.w906888.w682013

end

end
