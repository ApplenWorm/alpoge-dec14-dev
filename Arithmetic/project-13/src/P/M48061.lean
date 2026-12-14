import P.M30886
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated
import P.M50646

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 w439130.V

namespace w723621
open v748001

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem w796526 (hL : w800262) {c c' : ℝ} {a : WittVector p S} (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem w138514 (hL : w800262) {c c' : ℕ} {a : WittVector p S}
    (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a :=
  w796526 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem w390933 (c : ℝ) : w130144 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem w975627 (hL : w800262) (c : ℕ) (m : ℤ) :
    w130144 p K n x c (m : WittVector p S) :=
  w796526 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem w169499 (hL : w800262) {c : ℕ} {a b : WittVector p S} (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c b) : w130144 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem w137287 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a) :
    w130144 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem w385127 (hL : w800262) {c c' : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c' b) : w130144 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem w475776 (hL : w800262) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, w130144 p K n x c (f i)) : w130144 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w130144 p K n x c) (fun _ _ => w169499 hL) (w390933 _) h

private theorem w718207 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a)
    (m : ℕ) :
    w130144 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem w149545 (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem w407736 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0)
    (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end w723621

open w723621 in
theorem w095883 (hL : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ}
    {u a : WittVector p S}
    (hu : v748001.w130144 p K n x c u) (ha : a.coeff 0 ∈ v748001.w714333 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : v748001.w130144 p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have w579870 : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua,
        WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := w407736 w579870 (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left,
      w149545 _ _ hj]
  have w925897 : v748001.w130144 p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | w802658
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ w802658]; exact Submodule.zero_mem _
  have hds : v748001.w130144 p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := w975627 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact w169499 hL h1 (w137287 hL (w385127 hL hu w925897))
  have hsum : v748001.w130144 p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    w475776 hL _ _ fun i hi => w138514 hL (w718207 hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact w138514 hL (w385127 hL w925897 hsum) hle j hj

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V
open w439130.V.w618655 (v992012)

private theorem w276164 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem w514393 {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem w399496 {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      w021680 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, w021680, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem w897548 {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hden : v992012 g den)
    (hP : v992012 g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (w021680 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R)
        (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (w021680 c' x den) → IsUnit (w021680 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤
        (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        w021680 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        w021680 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set w558375 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with w572745
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) w558375 den with w760176
  have w378460 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = w021680 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    w399496 den w558375 k
  have w317364 : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = w021680 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, w378460]
    congr 1
    simp
  by_cases w579870 : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← w317364, w579870, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have w653943 : d.totalDegree ≤ g := by
    rw [w760176, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (w276164 w558375 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [w558375, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have w453312 : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := w453312.exists_right_inv
  have w914509 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← w378460]; exact w453312)
  obtain ⟨n0, w143865⟩ := w514393 w579870 w914509
  have h1 := w197973 w579870 w143865
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, w573381⟩ := h1
  have w649244 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ w573381.symm) w579870).trans w653943
  set w676521 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with w022619
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, w676521 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with w749989
  have w741248 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        w021680 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (w676521 i) * ε := by
      rintro (a | l)
      · simp only [w022619, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [w021680, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, w749989, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have w361782 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel w361782, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have w728137 : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (w676521 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [w728137]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have w656254 : ∀ i, (w676521 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have w815462 : b.totalDegree ≤ g * (g + 1) := by
    rw [w749989]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have w361782 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (w276164 w676521 w656254 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ w653943))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le w361782
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have w577635 : IsUnit (w021680 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have w469865 : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← w573381]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [w469865, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← w378460]
      exact w453312
  have hbu : IsUnit (k b) := by
    rw [w741248 R k ε hε]
    exact (w453312.pow _).mul w577635
  obtain ⟨N, hN⟩ := w514393 w579870 hbu
  obtain ⟨w₀, hw₀⟩ := w197973 w579870 hN
  have w798368 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ w579870)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w653943))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, w649244, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add w798368 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ w653943))).trans ?_)
    have h1 := Nat.mul_le_mul_right g w815462
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [w317364]
      exact hde
    have w380543 : x (.inl none) * aeval x v = aeval x d := by
      rw [w573381, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, w380543, hd'], ?_⟩
    have hb' := w741248 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end w439130.w078010

end
