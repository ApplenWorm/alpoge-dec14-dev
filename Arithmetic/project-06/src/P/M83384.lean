import P.M18618
import P.M84837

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
