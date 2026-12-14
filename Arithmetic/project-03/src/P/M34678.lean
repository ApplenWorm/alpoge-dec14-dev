module
public import P.M81242
public import P.M68537
public import P.M68602
public import P.M77993
public import P.M81379
public import P.M50398

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w901085 w526300)
open Fintype (card)

namespace w049374
open w749950

variable {K μ : Type} [Field K] [CharZero K]

def v489398 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def w110439 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem w833000 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (w110439 A i) = v489398 A y i := by
  simp [w110439, v489398, map_sum]

theorem w716145 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem w340495 [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (v489398 A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (v489398 A y j) fun i => v489398 A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (v489398 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (v489398 A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (v489398 A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (v489398 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (v489398 A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine w439130.V.w618655.v074912.w297465.w924115 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [v489398]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have w462571 : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (v489398 A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (w462571 _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, w883164, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (w462571 _ hn)) hind
    obtain ⟨c, w643909, hc⟩ := w439130.V.w618655.v074912.w384854 w439130.V.w618655.v074912.w653575 ℚ K
      {i // i ≠ j} (v489398 A y j) (fun i => v489398 A y i) P D hP0 w883164 hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have w365541 : ∀ k, v489398 A' y k = v489398 A y (e k) - (c (e k) : K) * v489398 A y j := by
      intro k
      simp only [v489398, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast w643909 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have w181343 : Set.range (v489398 A' y) =
          Set.range fun i : {i // i ≠ j} => v489398 A y i - (c i : K) * v489398 A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (w365541 k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [w365541]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (v489398 A' y))) (v489398 A y j) := by
        rw [w181343]
        exact hc
      have w264725 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (v489398 A' y))) (v489398 A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : v489398 A y i = v489398 A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * v489398 A y j := by
            rw [w365541]
            simp
          rw [hi]
          refine (w439130.V.w618655.v074912.w297465.w924115
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact w439130.V.w618655.v074912.w297465.w924115 (natCast_mem _ _)
      exact w439130.V.w618655.v074912.w297465.w992303
        (fun x hx => w716145 w264725 hx) (hint m)

theorem w477317 {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra w592256
  have w808703 := (hS.option_iff_transcendental (w j)).2 w592256
  have w660186 : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((w660186 i h).trans (w660186 i' h').symm)
  have w627888 : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert w808703.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [w660186 i h]
  have := hmax _ w627888
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem w587752 {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : v686540 X L y f) : v686540 X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (w439130.w966260.w930355.w848758 _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem w889084 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem w068593 [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : v721114 X b (w110439 A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (w439130.w966260.w930355.w856059 _ _) (le_trans ?_ hM)
    calc ∑ m, w526300 (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, w439130.w966260.w930355.w289370]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem w587525 (hS : w395949) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, v686540 X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : v686540 X (L + w353121 a 1) T (v489398 A y i) := by
  have w989617 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← w833000]
  exact (hS a X L s K μ T y hT hs w073567 hX w989617 hy).1 _ (w068593 A hL hA hM i)

theorem w132562 (hS : w395949) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, v686540 X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (w578199 : ¬ AlgebraicIndependent ℚ (v489398 A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + w353121 a 1 + w353121 a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (v489398 A y j) fun i => v489398 A y i) P = 0 := by
  classical
  obtain ⟨j, S, w839087, hind, halg⟩ := w477317 (v489398 A y) w578199
  have hw : ∀ i, v686540 X (L + w353121 a 1) T (v489398 A y i) := w587525 hS T y A M hT hs w073567 hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + w353121 a 1) s K S T (fun i : S => v489398 A y i) hT hs
    (w073567.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (v489398 A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => w839087 (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((w889084 _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (v489398 A y j) fun i => v489398 A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (v489398 A y j) fun i => v489398 A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem w468602 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem w446965 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem w563236 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem w025414 {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : v721114 X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, v721114 X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have w795580 : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (w563236 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp w713276
    have := w795580 k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := w795580 k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold w526300
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem w326258 {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, w527694, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) w527694
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have w432456 : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, w468602, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint w432456)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← w468602, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end w049374

open w049374 w749950 in
theorem w855185 : w049374 := by
  intro w479239 hFH hS a X L s K μ _ _ _ T y b hT hs w073567 hX hμ hy hb hint
  classical
  set L₀ := L + w353121 a 2 with w706792
  set D := size (L₀ + w353121 a 1 + w353121 a 1) with hD
  have w426148 : a ≤ L₀ := le_trans w073567 (Nat.le_add_right _ _)
  have hy₀ : ∀ m, v686540 X L₀ T (y m) := fun m => w587752 hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := w171607 hX hμ
  obtain ⟨r, A, hr, hA, hind, w110784⟩ := w340495 y D (fun ι _ A hι hA w578199 =>
    w132562 hS T y ((D + 1) ^ card μ) hT hs w426148 hX hμ hy₀ hM ι A hι hA w578199)
  set z := v489398 A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    w439130.V.w618655.v074912.w297465.w992303 (fun x hx => w716145 w110784 hx) hint
  have hzs : ∀ i, v686540 X (L₀ + w353121 a 1) T (z i) := fun i => w587525 hS T y A _ hT hs w426148 hX hμ hy₀ hA hM i
  have w735844 : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨w495851, w255963, w117913, hPz⟩ := (hS a X (L₀ + w353121 a 1) s K (Fin r) T z hT hs (w426148.trans (Nat.le_add_right _ _))
    hX w735844 hzs).2 b (w587752 hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set w299855 := MvPolynomial.map (Int.castRingHom ℚ) w495851 with w190757
  have w871164 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have w090257 : w299855 ≠ 0 := fun h => w255963 (w871164 _ (by rw [← w190757, h, map_zero]))
  have w158248 : aeval (fun o : Option (Fin r) => o.elim b z) w299855 = 0 := by
    rw [w190757, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, w325611, w939007, hW⟩ := w326258 z b hind hbz w299855 w158248
  have w537358 : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, w939007.coeff_natDegree]
    simp
  have w860985 : w299855.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans w117913.1
  have w000035 : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := w325611
    have w547309 : W ≠ 0 := by rintro rfl; exact w090257 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact w090257 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain w547309 hV0
    rw [← hV] at this
    omega
  have w345303 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have w732747 : ∀ α, w351061.ht (w299855.coeff α) ≤ D * Real.log X := by
    intro α
    rw [w190757, MvPolynomial.coeff_map, eq_intCast]
    have hle : (w495851.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ w117913.2
      by_cases hα : α ∈ w495851.support
      · exact Finset.single_le_sum (f := fun β => (w495851.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (w385536 _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have w369059 := hFH a D ℚ (Option (Fin r)) w299855 W (D * Real.log X) hcard w090257 w860985 w732747 w325611 w537358
  generalize hG : (v817492.w522146 a)^[81] = G at w369059
  have w075897 : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (w479239 a).2.1 81 b
  have w152520 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) w345303; linarith)
  obtain ⟨N, w623691, hN, w937041, w124868, w733615⟩ := v660136 W (a + 1) D _ w152520
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) w000035 w369059
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have w239942 : w526300 w623691 ≤ X ^ e := by
    have h1 := w177724 hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (w526300 w623691 : ℝ) ≤ (X : ℝ) ^ e := by
      refine w733615.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := w575994 G w073567 w075897
  have w998440 : v721114 X e w623691 := ⟨w124868.trans hfin.1, w239942⟩
  set Q := optionEquivLeft ℤ (Fin r) w623691 with w880091
  set ψ := (aeval (w110439 A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [w880091, w446965, w937041, map_mul, optionEquivLeft_C]
  have w271182 : Q.leadingCoeff = C (N : ℤ) := by
    apply w871164 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (w871164 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, w939007.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have w039083 : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have w226095 : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + w353121 a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨w382668, w894379⟩ := w025414 w623691 w998440
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (w382668.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [w271182, w039083]; exact w226095), w271182, w039083]
  · rw [Polynomial.coeff_map]
    have hsub := (w439130.w966260.w930355.w848758 (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (w110439 A) (w894379 k)
      (w068593 A Nat.one_le_two_pow hA hM)
    exact (w439130.w966260.w930355.w848758 μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, w833000, hz]
    rw [Polynomial.eval₂_map, hcomp, w468602, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, w937041,
      map_mul, hW, mul_zero]

end w439130.V.w121505
