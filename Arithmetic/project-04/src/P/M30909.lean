module
public import P.M24537
public import P.M73581
public import P.M00406
public import P.M40838
public import P.M80300
import P.M47446
import P.M83996
import P.M97068

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section w507421

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def v163401 (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma w428354 {x : K} (h : x ∈ v.valuationSubring) :
    v163401 v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [v163401, h, ↓reduceDIte]

private lemma w868747 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    v163401 v (x + y) = v163401 v x + v163401 v y := by
  rw [w428354 v (add_mem hx hy), w428354 v hx, w428354 v hy, ← map_add]; rfl

private lemma w575203 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    v163401 v (x - y) = v163401 v x - v163401 v y := by
  rw [w428354 v (sub_mem hx hy), w428354 v hx, w428354 v hy, ← map_sub]; rfl

private lemma w554894 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    v163401 v (x * y) = v163401 v x * v163401 v y := by
  rw [w428354 v (mul_mem hx hy), w428354 v hx, w428354 v hy, ← map_mul]; rfl

private lemma w630673 {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    v163401 v (x ^ n) = v163401 v x ^ n := by
  rw [w428354 v (pow_mem hx n), w428354 v hx, ← map_pow]; rfl

private lemma w831533 : v163401 v (1 : K) = 1 := by
  rw [w428354 v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma w050484 {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : v163401 v (∑ t ∈ s, f t) = ∑ t ∈ s, v163401 v (f t) := by
  rw [w428354 v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ v163401 v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (w428354 v (hf t t.2)).symm

private lemma w129424 {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma w462185 {x : K} (h : v x = 1) : v163401 v x ≠ 0 := by
  rw [w428354 v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (w129424 v h)

private lemma w032015 {x : K} (h : v x < 1) : v163401 v x = 0 := by
  rw [w428354 v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra w713276
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 w713276).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma w454825 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    v163401 v (x / y) = v163401 v x / v163401 v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (w462185 v hy), ← w554894 v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma w668954 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma w813748 {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    w793944 a c d s x ∈ v.valuationSubring ∧
      v163401 v (w793944 a c d s x) = w793944 (fun t ↦ v163401 v (a t)) (fun t ↦ v163401 v (c t))
        (fun t ↦ v163401 v (d t)) s (v163401 v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      v163401 v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        v163401 v (c t) / (v163401 v x - v163401 v (a t)) ^ 2 + v163401 v (d t) / (v163401 v x - v163401 v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := w668954 v (hc t ht) h2
    have w066881 := w668954 v (hd t ht) h1
    refine ⟨add_mem m1 w066881, ?_⟩
    rw [w868747 v m1 w066881, w454825 v (hc t ht) h2, w454825 v (hd t ht) h1,
      w630673 v (sub_mem hx (ha t ht)), w575203 v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [w793944]
  refine ⟨add_mem hx hS, ?_⟩
  rw [w868747 v hx hS, w050484 v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end w507421

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma w930345 {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma w879914 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma w074179 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma w787327 {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((w793944 a c d s x : K) : ℂ) = w793944 (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [w793944]

private lemma w871358 {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    w793944 a c d s x = w793944 a' c' d' s x := by
  simp only [w793944]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma w726083 (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure w652785 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : w027482 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def w043532 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def w919333 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * w043532 M K t ^ 3 - toK K M.g₂ * w043532 M K t - toK K M.g₃) / 2

private noncomputable def w184345 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * w043532 M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma w471881 (H : w652785 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (w043532 M K t : ℂ) = M.weierstrassP t :=
  w074179 (H.hK t htm ht).1

private lemma w499493 (H : w652785 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : w043532 M K t ∈ v.valuationSubring :=
  w678625 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.w738076 H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma w051922 (H : w652785 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (w043532 M K t - w043532 M K u) = 1 :=
  w848633 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.w738076 H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma w324502 (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : w043532 M K t = w043532 M K u := by
  simp only [w043532, w726083 M h]

private lemma w271375 (H : w652785 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    v163401 v (w043532 M K t) = v163401 v (w043532 M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [w324502 M K h]⟩
  by_contra hn
  push Not at hn
  apply w462185 v (w051922 H htm ht hum hu hn.1 hn.2)
  rw [w575203 v (w499493 H htm ht) (w499493 H hum hu), h, sub_self]

private lemma w679898 (H : w652785 M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [w879914 H.hg₂]; exact H.hv₂

private lemma w721325 (H : w652785 M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [w879914 H.hg₃]; exact H.w738076

private lemma w503415 (H : w652785 M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma w130538 (H : w652785 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : w919333 M K t ∈ v.valuationSubring := by
  have hx := w499493 H htm ht
  refine w668954 v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (w679898 H) hx)) (w721325 H)) H.h2

private lemma w977796 (H : w652785 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : w184345 M K t ∈ v.valuationSubring := by
  have hx := w499493 H htm ht
  exact w668954 v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (w679898 H))
    (w503415 H)

private lemma w408467 (H : w652785 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : v163401 v (w919333 M K t) ≠ 0 ∨ v163401 v (w184345 M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply w462185 v
    have h := w868633 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.w738076 H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [w184345, map_div₀, w503415 H, div_one, w879914 H.hg₂]
    exact h
  · left
    apply w462185 v
    have hY := w341759 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.w738076 H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have w776505 : (w915742 M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [w915742, (H.hK t htm ht).2]
    have hnum : 4 * w043532 M K t ^ 3 - toK K M.g₂ * w043532 M K t - toK K M.g₃ =
        w915742 M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [w776505, w471881 H htm ht, w074179 H.hg₂, w074179 H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [w919333, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section w522759

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma w130909 (hs : w464293 M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (w428727 M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def w637471 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * w043532 M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def w145445 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * w043532 M K t ^ 3 - 21 * toK K M.g₂ * w043532 M K t - 14 * toK K M.g₃)

private lemma w642815 (H : w652785 M K v m) (hs : w464293 M Λ s) (hms : s.card + 1 ∣ m) :
    (w637471 M K s : ℂ) = Λ.g₂ := by
  rw [w110336 hs, w637471]
  push_cast
  rw [w074179 H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  rw [w471881 H htm ht']
  rfl

private lemma w475994 (H : w652785 M K v m) (hs : w464293 M Λ s)
    (hms : s.card + 1 ∣ m) : (w145445 M K s : ℂ) = Λ.g₃ := by
  rw [w143140 hs, w145445]
  push_cast
  rw [w074179 H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  rw [w471881 H htm ht', w074179 H.hg₂]
  rfl

private lemma w697633 (H : w652785 M K v m) (hs : w464293 M Λ s) (hms : s.card + 1 ∣ m) :
    w637471 M K s ∈ v.valuationSubring := by
  refine add_mem (w679898 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (w499493 H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (w679898 H))

private lemma w434627 (H : w652785 M K v m) (hs : w464293 M Λ s)
    (hms : s.card + 1 ∣ m) : w145445 M K s ∈ v.valuationSubring := by
  refine add_mem (w721325 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  have hx := w499493 H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (w679898 H)) hx)) (mul_mem (ofNat_mem _ 14) (w721325 H))

private noncomputable def w121943 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  w793944 (w043532 M K) (w919333 M K) (w184345 M K) s (w043532 M K z)

private lemma w565083 (H : w652785 M K v m) (hs : w464293 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (w172296 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (w043532 M K z - w043532 M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  have w208087 := (hs.2.1 t ht).1
  exact w051922 H w172296 (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) w208087))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) w208087))

private lemma w042467 (H : w652785 M K v m) (hs : w464293 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (w172296 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (w121943 M K s z : ℂ) = Λ.weierstrassP z := by
  have w926280 : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have w713276 : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have w573381 := w565083 H hs hms w172296 hz ht
    rw [show w043532 M K z = w043532 M K t by simp only [w043532, h], sub_self, map_zero] at w573381
    exact zero_ne_one w573381
  rw [w471285 hs w926280 w713276, w121943, w787327, w471881 H w172296 w926280]
  refine w871358 _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := w130909 hs hms ht
  refine ⟨w471881 H htm ht', ?_, ?_⟩
  · rw [w919333]
    push_cast
    rw [w471881 H htm ht', w074179 H.hg₂, w074179 H.hg₃]
    rfl
  · rw [w184345]
    push_cast
    rw [w471881 H htm ht', w074179 H.hg₂]
    rfl

private lemma w229033 (H : w652785 M K v m) (hs : w464293 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (w172296 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    w121943 M K s z ∈ v.valuationSubring ∧ v163401 v (w121943 M K s z) =
      w793944 (fun t ↦ v163401 v (w043532 M K t)) (fun t ↦ v163401 v (w919333 M K t)) (fun t ↦ v163401 v (w184345 M K t)) s
        (v163401 v (w043532 M K z)) :=
  w813748 v _ _ _ s _
    (fun _ ht ↦ w499493 H (w130909 hs hms ht).1 (w130909 hs hms ht).2)
    (fun _ ht ↦ w130538 H (w130909 hs hms ht).1 (w130909 hs hms ht).2)
    (fun _ ht ↦ w977796 H (w130909 hs hms ht).1 (w130909 hs hms ht).2)
    (w499493 H w172296 fun h ↦ hz (hs.1 h)) fun _ ht ↦ w565083 H hs hms w172296 hz ht

end w522759

private lemma w127390 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (w787782 a s).eval x ≠ 0 ∧
      w793944 a c d s x = (w488802 a c d s).eval x / (w787782 a s).eval x := by
  have hD : (w787782 a s).eval x ≠ 0 := by
    simp only [w787782, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [w074348 a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma w225976 {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (w579846 : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → w568242 k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases w052202 v h2 h3 hG₂ w579846 hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [w568242]
    push_cast [w930345]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [w568242]
    push_cast [w930345]
    rw [hg₂, hg₃, hw]
    ring

private lemma w571564 {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (w675658 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [w675658 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact w675658 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem w889658 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : w027482 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : w464293 M Λ₁ s₁) (hs₂ : w464293 M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (w435328 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (w641926 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (w369588 : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (w675658 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : w568242 k Λ₁ z ∈ K)
      (h₂ : w568242 k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * w488802 a c d s₁ ^ e * w787782 a s₂ ^ e = C l * w488802 a c d s₂ ^ e * w787782 a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : w652785 M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, w738076, hΔ, hm0, hm, hK⟩
  have w032197 : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ w641926 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [w130909 hs₁ hm₁ ht, w130909 hs₂ hm₂ ht]
  have w731726 : w637471 M K s₁ ^ 3 - 27 * w145445 M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (w744110 w532041 Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [w930345] at h'
    rw [w642815 H hs₁ hm₁, w475994 H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, w166399, hC, hW⟩ :=
    w225976 v h2 h3 (w697633 H hs₁ hm₁) (w434627 H hs₁ hm₁) w731726
  obtain ⟨B, hB₁, hB₂, w808111⟩ : ∃ B : K, v (C (w637471 M K s₁) (w145445 M K s₁)) ≤ v B ∧
      v (C (w637471 M K s₂) (w145445 M K s₂)) ≤ v B ∧
      (B = C (w637471 M K s₁) (w145445 M K s₁) ∨ B = C (w637471 M K s₂) (w145445 M K s₂)) := by
    by_cases h : v (C (w637471 M K s₂) (w145445 M K s₂)) ≤ v (C (w637471 M K s₁) (w145445 M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have w500740 : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have w036682 : ∀ z ∈ Z, v163401 v (B⁻¹ * C (w637471 M K s₁) (w145445 M K s₁)) *
      (w488802 (fun t ↦ v163401 v (w043532 M K t)) (fun t ↦ v163401 v (w919333 M K t)) (fun t ↦ v163401 v (w184345 M K t))
        s₁).eval (v163401 v (w043532 M K z)) ^ e *
      (w787782 (fun t ↦ v163401 v (w043532 M K t)) s₂).eval (v163401 v (w043532 M K z)) ^ e =
      v163401 v (B⁻¹ * C (w637471 M K s₂) (w145445 M K s₂)) *
      (w488802 (fun t ↦ v163401 v (w043532 M K t)) (fun t ↦ v163401 v (w919333 M K t)) (fun t ↦ v163401 v (w184345 M K t))
        s₂).eval (v163401 v (w043532 M K z)) ^ e *
      (w787782 (fun t ↦ v163401 v (w043532 M K t)) s₁).eval (v163401 v (w043532 M K z)) ^ e := by
    intro z hz
    have w172296 := w435328 z hz
    obtain ⟨hR₁, hr₁⟩ := w229033 H hs₁ hm₁ w172296 (w641926 z hz)
    obtain ⟨hR₂, hr₂⟩ := w229033 H hs₂ hm₂ w172296 (w369588 z hz)
    have hw₁ := hW Λ₁ _ _ _ z (w642815 H hs₁ hm₁) (w475994 H hs₁ hm₁)
      (w042467 H hs₁ hm₁ w172296 (w641926 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (w642815 H hs₂ hm₂) (w475994 H hs₂ hm₂)
      (w042467 H hs₂ hm₂ w172296 (w369588 z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨w568242 k₀ Λ₁ z, h⟩ : K) =
        C (w637471 M K s₁) (w145445 M K s₁) * w121943 M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨w568242 k₀ Λ₂ z, h⟩ : K) =
        C (w637471 M K s₂) (w145445 M K s₂) * w121943 M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (w637471 M K s₁) (w145445 M K s₁) * w121943 M K s₁ z ^ e -
        B⁻¹ * C (w637471 M K s₂) (w145445 M K s₂) * w121943 M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le w500740).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := w032015 v hlt'
    rw [w575203 v m₁ m₂, sub_eq_zero, w554894 v (hL _ hB₁) (pow_mem hR₁ e),
      w554894 v (hL _ hB₂) (pow_mem hR₂ e), w630673 v hR₁, w630673 v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, w464293 M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', v163401 v (w043532 M K z) ≠ v163401 v (w043532 M K t) := by
      intro s' Λ' hs' hm' w466383 t ht h
      obtain ⟨htm, ht'⟩ := w130909 hs' hm' ht
      apply w462185 v (w565083 H hs' hm' w172296 w466383 ht)
      rw [w575203 v (w499493 H w172296 (w032197 z hz)) (w499493 H htm ht'), h, sub_self]
    obtain ⟨w371426, hq₁⟩ := w127390 (fun t ↦ v163401 v (w043532 M K t)) (fun t ↦ v163401 v (w919333 M K t))
      (fun t ↦ v163401 v (w184345 M K t)) s₁ (hx hs₁ hm₁ (w641926 z hz))
    obtain ⟨w463963, hq₂⟩ := w127390 (fun t ↦ v163401 v (w043532 M K t)) (fun t ↦ v163401 v (w919333 M K t))
      (fun t ↦ v163401 v (w184345 M K t)) s₂ (hx hs₂ hm₂ (w369588 z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ w371426) (pow_ne_zero _ w463963)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ v163401 v (w043532 M K z)).card :=
    w571564 _ w675658 fun z hz z' hz' h ↦
      (w271375 H (w435328 z hz) (w032197 z hz) (w435328 z' hz') (w032197 z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ v163401 v (w043532 M K z)).card :=
    (Nat.mul_le_mul_right _ w166399).trans_lt (by omega)
  obtain ⟨hlm, w759487⟩ := w101095 (w797554 _ _ _ s₁) (w604547 _ _ _ s₁)
    (w286100 _ s₁) (w559465 _ s₁) (w797554 _ _ _ s₂)
    (w604547 _ _ _ s₂) (w286100 _ s₂) (w559465 _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact w036682 z hz
  have hl : v163401 v (B⁻¹ * C (w637471 M K s₁) (w145445 M K s₁)) ≠ 0 := by
    rcases w808111 with h | h
    · rw [← h, inv_mul_cancel₀ hB0, w831533]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, w831533]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := w462185 v h2
    rw [w428354 v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ v163401 v (w043532 M K t),
    fun t ↦ v163401 v (w919333 M K t), fun t ↦ v163401 v (w184345 M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at w759487
    exact w759487
  · intro t ht u hu'
    exact w271375 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := w324502 M K ((w271375 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [w919333, hp], by simp only [w184345, hp]⟩
  · intro t ht
    exact w408467 H (hu t ht).1 (hu t ht).2

end w387988.v622112
