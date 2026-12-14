import P.M83199
import P.M47422
import P.M89879
import P.M95203
import P.M49866

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w148073

open w439130.w705092.w151119

variable {R : Type} [CommRing R]

def w570966 (F : w042895 R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma w222551 {R' : Type} [CommRing R'] (φ : R →+* R') (F : w042895 R) (i k : ℕ) :
    w570966 (map φ F) i k = φ (w570966 F i k) := by
  unfold w570966
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m w118301 hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp w118301).2⟩)

def w140197 (δ : ℕ) : Fin (w236986 δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, w438592.v100749.w368080.w781011])).symm



def w808088 (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma w646575 (D : ℕ) (m : Fin 3 →₀ ℕ) :
    w808088 D m 0 = m 0 ∧ w808088 D m 1 = D - m 0 - m 2 ∧ w808088 D m 2 = m 2 := by
  simp [w808088]

def v089293 (D : ℕ) (F : w042895 R) : w042895 R :=
  ∑ m ∈ F.support, monomial (w808088 D m) (F.coeff m)

lemma w676272 {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (w808088 D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := w646575 D m
  rw [h0, h1, h2]
  omega

lemma w548430 {F : w042895 R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma v786488 {F : w042895 R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (v089293 D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact w676272 ((w548430 hm).trans hD)

lemma w631035 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : w042895 R) :
    aeval X (v089293 D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [v089293, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, w860464, h2⟩ := w646575 D m
  rw [h0, w860464, h2, h1]
  simp

lemma w314467 (D : ℕ) (m t : Fin 3 →₀ ℕ) : w808088 D m = w808088 D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(w646575 D m).1, (w646575 D t).1] using congrArg (· 0) h,
      by simpa [(w646575 D m).2.2, (w646575 D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [w808088, h0, h2]

lemma w443749 {F : w042895 R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (v089293 D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (w646575 D m).2.2]
  exact hF m hm

lemma v009897 (D : ℕ) (F : w042895 R) (t : Fin 3 →₀ ℕ) :
    (v089293 D F).coeff (w808088 D t) = w570966 F (t 0) (t 2) := by
  simp only [v089293, coeff_sum, coeff_monomial, w314467, w570966]
  rw [Finset.sum_filter]

lemma w913406 {D' : Type} [CommRing D'] [IsDomain D'] (hK : v983226) {δ : ℕ} {G : w042895 D'}
    {X : Fin 3 → D'⸨X⸩} (hP : w747219 δ G X) {F : w042895 D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : w570966 F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := v786488 (F := F) (D := D) (by omega)
  have hz := w438592.v100749.w488337.v567804 hK hP hH (w443749 hF)
    (by rw [w631035 hP.2.2.2.2.1, h0])
  have := v009897 D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def w014405 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (M : ℕ) : w042895 R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (w438592.v100749.w464814.w938263 hP hM)).1 :
    ∃ F : w042895 R, aeval X F = _) else 1

def w039218 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (M : ℕ) : w042895 R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (w438592.v100749.w566998.w616728 hδ hP.1
    hP.2.2.1 (v786488 (F := w014405 hP M) le_rfl))) else 0


lemma w759540 (hB : w226772) {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    w747219 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, w966046, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [w966046]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def w619216 (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → w042895 D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def w755467 {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → w042895 S) (n : ℕ) : Fin (w236986 δ) → S :=
  fun ι => if (w140197 δ ι).1.2 ≤ n + 1 then w570966 (E n) (n + 1 - (w140197 δ ι).1.2) (w140197 δ ι).1.1 else 0

end Domain

def w727282 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma w997740 {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : w727282 φ x = x.map φ := rfl

lemma w261033 {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : w042895 R) :
    aeval (fun i => (X i).map φ) (map φ F) = w727282 φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [w997740]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma w270898 {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range) :
    w727282 φ u ∈ (aeval (fun i => (X i).map φ) : w042895 R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, w261033 φ X U⟩

lemma w786789 {R' : Type} [CommRing R'] (φ : R →+* R') (F : w042895 R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma w681619 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range, 1 - aeval X (w014405 hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (w014405 hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range, aeval X (w014405 hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (w438592.v100749.w464814.w938263 hP hM)
  have w107972 : aeval X (w014405 hP M) = Classical.choose
      (w438592.v100749.w464814.w938263 hP hM) := by
    unfold w014405
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : w042895 R, aeval X F = _)
  rw [w107972]
  exact hspec.2

lemma w110488 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (w039218 hP M) < δ ∧ ∃ Q, v089293 (w014405 hP M).totalDegree (w014405 hP M) =
      G * Q + w039218 hP M := by
  unfold w039218
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (w438592.v100749.w566998.w616728 hδ hP.1
    hP.2.2.1 (v786488 (F := w014405 hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma w933237 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (w039218 hP M) < δ := (w110488 hP hδ M).1

lemma w871908 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (w039218 hP M) = aeval X (w014405 hP M) := by
  obtain ⟨Q, hQ⟩ := (w110488 hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [w631035 hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma w362346 (hB : w226772) {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    w619216 δ (fun i => (X i).map φ) (fun n => map φ (w039218 hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra w522544
    obtain rfl : δ = 0 := by omega
    have w754179 : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with w736210 | w736210
      · simp [w736210] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree w736210
        have w094850 : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [w094850, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [w754179, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := w681619 hP hM
  have w107972 : aeval (fun i => (X i).map φ) (map φ (w039218 hP (n + 1))) =
      w727282 φ (aeval X (w014405 hP (n + 1))) := by
    rw [w261033, w871908 hP hδ]
  have hX : ∀ i, (X i).map φ = w727282 φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (w786789 φ _) (w933237 hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨w727282 φ u, w270898 φ hu, ?_⟩
    beta_reduce
    rw [w107972, hX, ← map_one (w727282 φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨w727282 φ w, w270898 φ hw, ?_⟩
    beta_reduce
    rw [w107972, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨w727282 φ t, w270898 φ ht, ?_⟩
    beta_reduce
    rw [w107972, hX, hX, ← map_mul, he, map_mul]

lemma w643097 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    w755467 δ (fun n => map φ (w039218 hP (n + 1))) n = φ ∘ w755467 δ (fun n => w039218 hP (n + 1)) n := by
  funext ι
  simp only [w755467, Function.comp_apply]
  split_ifs
  · exact w222551 φ _ _ _
  · exact (map_zero φ).symm

end w439130.w705092.w151119.w438592.v100749.w148073
