import P.M83913
import P.M61021
import P.M25704
import P.M16577
import P.M46096

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208
open w439130.w705092.w541206 MvPolynomial w267173 w887182 w718260

variable {R : Type} [CommRing R]

private theorem w187841 {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem w367800 {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' w713276 => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) w713276

private theorem w645459 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : w371391 a y)
    (hz : w371391 b z) {F F' : MvPolynomial (Fin 2) R} (hF : w707149 a b y z F)
    (hF' : w707149 a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact w187841 (hF.2 m h)
    · exact w187841 (hF'.2 m h)
  have h0 := v567804 hy hz ((w045475 hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem w081735 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : w371391 a y)
    (hz : w371391 b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : w707149 a b y z F)
    (hyS : w799828 (S : Set R) a (a * b) y) (w055033 : w799828 (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have w204204 : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have w295639 : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      w799828 (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := w510329 hy (m 0)
    have h2 := w510329 hz (m 1)
    have h12 := w882896.w558704 h1 h2
    exact ⟨h12.2, h12.1, w729995 S h1.2 h2.2 (w412786 S hy.2 hyS _) (w412786 S hz.2 w055033 _)⟩
  have w835976 : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (w045475 hab).mono (fun m hm => w187841 (hF.2 m hm))
  have w147088 : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have w554065 : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := w191003 y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (w295639 m).2.1, mul_one, w835976] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub w554065.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub w554065.le]; push_cast; ring
      have h1 := w412786 S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := w412786 S hz.2 w055033 a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have w220781 : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨w713276, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(w295639 m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) w713276
      · have w056021 : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (w295639 m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs w220781
  have w683911 : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact w147088 _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [w204204, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (w683911 m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem w658395 {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : w371391 a y) (hz : w371391 b z) {F G : MvPolynomial (Fin 2) R} (hF : w707149 a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, w202065, hH⟩ := w055425 (a := a) hb hF.2 G
  have w152520 : H = 0 := v567804 hy hz ((w153388 hab).mono hH) (by
    have := congrArg (aeval ![y, z]) w202065
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [w202065, w152520, add_zero]⟩

private theorem w930583 [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : w371391 a y) (hz : w371391 b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : w707149 a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (w045475 hab).mono hL
  have w073567 : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : w371391 (a * b) (z ^ a) := w510329 hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have w619423 : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := w998395 hy hz L hmax
    rw [w367800 hinj hm₀, w073567, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := w998395 (N := a * b) hy hz L hle
  rw [w073567, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set w841755 : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have w153981 : w841755 0 = b := by simp [hmb]
  have w101398 : w841755 1 = 0 := by simp [hmb]
  have w960124 : w841755 0 * a + w841755 1 * b = a * b := by rw [w153981, w101398]; ring
  have w069878 : w841755 ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (w045475 hab (hL m' hm'.1) (show w841755 1 < a by rw [w101398]; exact ha) (hm'.2.trans w960124.symm)
      ▸ hm'.1) hc
  have w639332 : L.coeff w841755 = -1 := by
    rw [← w960124, w367800 hinj w069878] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : w841755 = m
  · subst hmm
    rw [w639332] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have w874352 : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m w874352) fun heq => hmm ?_
    exact (w045475 hab (hL m w874352) (show w841755 1 < a by rw [w101398]; exact ha) (heq.trans w960124.symm)).symm

private def v878620 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem w199332 {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (v878620 ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem w357863 {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : w371391 k y) :
    w371391 k (v878620 ρ y) :=
  ⟨by rw [w199332, hy.1, map_one], fun n hn => by rw [w199332, hy.2 n hn, map_zero]⟩

private theorem w685284 {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    v878620 ρ (aeval ![y, z] F) = aeval ![v878620 ρ y, v878620 ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (v878620 ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, w752861]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [w199332]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => v878620 ρ (![y, z] i)) = ![v878620 ρ y, v878620 ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem w001752 {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z)
    {w582045 : MvPolynomial (Fin 2) K} (w379302 : w707149 a b (v878620 ρ y) (v878620 ρ z) w582045) :
    ∃ F, w707149 a b y z F := by
  have w639332 : ∀ m, w582045.coeff m ∈ ρ.range := w081735 hab (w357863 ρ hy)
    (w357863 ρ hz) ρ.range w379302 (fun w _ => ⟨_, (w199332 ρ y _).symm⟩)
    (fun w _ => ⟨_, (w199332 ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : w582045 ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact w639332 m
  have w765507 : Function.Injective (v878620 ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← w199332, ← w199332, hxx])
  refine ⟨F, w765507 ?_, fun m hm => w379302.2 m ?_⟩
  · rw [w685284, hF, w379302.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = w582045 - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem w683135 (w814691 : w589792) (w811665 : w715122) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : w371391 a y) (hz : w371391 b z) {g : ℕ}
    (C : w569116 R g) (hC : C.v225906) (w567796 : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, w707149 a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨w497603, -, -, hmem, -⟩ := (w814691 R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have w374189 := ((w811665 (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) w497603 rfl).2.2
  let y' : (C.map ρ).ring := ⟨v878620 ρ y, hmem y w567796⟩
  let z' : (C.map ρ).ring := ⟨v878620 ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := w374189 a y' (w357863 ρ hy) ha
  obtain ⟨L, hL, w364312⟩ := w786614 (C.map ρ).ring y' z' a hfin hrank
  exact w001752 ρ hρ hab hy hz
    (w930583 ha hab (w357863 ρ hy) (w357863 ρ hz) hL w364312)

theorem w489238 : w809116 := by
  intro w814691 w811665 R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => w645459 hab hy hz hF hF',
    fun F S hF hyS w055033 m => w081735 hab hy hz S hF hyS w055033 m,
    fun F G hF hG => w658395 hb hab hy hz hF hG,
    fun g C hdom hC w567796 hzC => by
      have := hdom
      exact w683135 w814691 w811665 ha hab hy hz C hC w567796 hzC⟩

end w439130.w705092.w541206.v476208
