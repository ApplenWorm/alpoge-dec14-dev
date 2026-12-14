import Mathlib
import R.M13793
import R.M40679
import R.M01054

namespace w947660

open IsLocalRing

def w906127 (h r : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (r + 1)).filter fun β => ∑ i, β i = r

theorem w176719 {h r : ℕ} (β : Fin h → ℕ) :
    β ∈ w906127 h r ↔ ∑ i, β i = r := by
  simp only [w906127, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hβ => hβ.2
  · intro hs
    refine ⟨fun i => ?_, hs⟩
    have h1 : β i ≤ r := by
      rw [← hs]
      exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem w365252 {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (n : ℕ) :
    ((Nat.factorial n : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
  have hu : IsUnit ((Nat.factorial n : ℕ) : R) :=
    hunit _ (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h2 := hu.map (IsLocalRing.residue R)
  rw [map_natCast] at h2
  exact h2.ne_zero

theorem w388274 {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) {h : ℕ} (β : Fin h → ℕ) :
    (∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact w365252 hunit (β i)

private theorem w599262 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (r : ℕ) :
    ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ^ r →
      (∀ β : Fin h → ℕ, (∑ i, β i = r) → w889661 D β f ∈ IsLocalRing.maximalIdeal R) →
      f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
  induction r with
  | zero =>
    intro f _ hβ
    have h0 := hβ (fun _ => 0) (by simp)
    rw [w251325] at h0
    simpa using h0
  | succ r ih =>
    intro f hf hβ
    have key : ∀ i, D i f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
      intro i
      refine ih (D i f) ?_ ?_
      · have h1 := w294085 D (IsLocalRing.maximalIdeal R) (r + 1) hf
          (w599234 i)
        rw [w885254, w802523] at h1
        simpa using h1
      · intro β hβ'
        have hsum : ∑ j, (β + w599234 i) j = r + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hβ', w802523]
        have h2 := hβ (β + w599234 i) hsum
        rwa [w625827 D w065424 β i f] at h2
    have hfx : f ∈ Ideal.span (Set.range x) ^ (r + 1) := by rw [hx]; exact hf
    have hdx : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
      intro i; rw [hx]; exact key i
    have hres := w824035 k x D hD (hunit (r + 1) (by omega)) hfx hdx
    rw [hx] at hres
    exact hres

theorem w136670 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    (r : ℕ) {f : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r) :
    f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) ↔
      ∀ β ∈ w906127 h r, w889661 D β f ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro w596599 β hβ
    have hβ' : ∑ i, β i = r := (w176719 β).mp hβ
    have hm := w294085 D (IsLocalRing.maximalIdeal R) (r + 1) w596599 β
    rw [hβ'] at hm
    have hr1 : r + 1 - r = 1 := by omega
    rw [hr1, pow_one] at hm
    exact hm
  · intro w264725
    exact w599262 x D hx hD w065424 hunit r f hf
      (fun β hb => w264725 β ((w176719 β).mpr hb))

noncomputable def symbol {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
    {h : ℕ} (D : Fin h → Derivation k R R) (r : ℕ) (f : R) :
    MvPolynomial (Fin h) (IsLocalRing.ResidueField R) :=
  ∑ β ∈ w906127 h r,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
      ((∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R))⁻¹ *
        IsLocalRing.residue R (w889661 D β f))

theorem w712139 {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} {f : R}
    (h1 : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (h2 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1)) :
    w095171 f = (r : ℕ∞) := by
  have h3 : (r : ℕ∞) ≤ w095171 f := (w322495 f r).mpr h1
  have h4 : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ w095171 f) := fun hc =>
    h2 ((w322495 f (r + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : r ≤ m := by exact_mod_cast h3
  have hlt : m < r + 1 := by exact_mod_cast h4
  have w049095 : m = r := by omega
  exact_mod_cast w049095

private theorem w204189 {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {I : Ideal R} (h1 : I ≤ IsLocalRing.maximalIdeal R ^ n)
    (h2 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)) : w770989 I = (n : ℕ∞) := by
  have h3 : (n : ℕ∞) ≤ w770989 I := (w620079 I n).mpr h1
  have h4 : ¬ (((n + 1 : ℕ) : ℕ∞) ≤ w770989 I) := fun hc =>
    h2 ((w620079 I (n + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : n ≤ m := by exact_mod_cast h3
  have hlt : m < n + 1 := by exact_mod_cast h4
  have w049095 : m = n := by omega
  exact_mod_cast w049095

private theorem w263299 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) : w095171 f ≠ ⊤ := by
  intro hfo
  refine hf ?_
  have h1 : ∀ n : ℕ, Ideal.span ({f} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n := by
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine (w322495 f n).mp ?_
    rw [hfo]
    exact le_top
  have h2 : Ideal.span ({f} : Set R) = ⊥ :=
    (w188538 _).mp ((w193777 _).mpr h1)
  have h3 : f ∈ Ideal.span ({f} : Set R) := Ideal.subset_span rfl
  rw [h2, Ideal.mem_bot] at h3
  exact h3

private def w294808 (N : ℕ) {h : ℕ} (β : Fin h → ℕ) : ℕ := ∑ i, β i * N ^ (i : ℕ)

private theorem w216944 (N : ℕ) {h : ℕ} (β γ : Fin h → ℕ) :
    w294808 N (fun i => β i + γ i) = w294808 N β + w294808 N γ := by
  simp only [w294808, add_mul]
  rw [Finset.sum_add_distrib]

private theorem w515100 (N : ℕ) {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    w294808 N δ = δ 0 + (w294808 N fun i : Fin n => δ i.succ) * N := by
  simp only [w294808]
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

private theorem w623436 (N : ℕ) (hN : 0 < N) : ∀ (h : ℕ) (β γ : Fin h → ℕ),
    (∀ i, β i < N) → (∀ i, γ i < N) → w294808 N β = w294808 N γ → β = γ := by
  intro h
  induction h with
  | zero =>
    intro β γ _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro β γ hβ hγ hsum
    rw [w515100 N β, w515100 N γ] at hsum
    have h0 : β 0 = γ 0 := by
      have w245098 : (β 0 + (w294808 N fun i : Fin n => β i.succ) * N) % N
          = (γ 0 + (w294808 N fun i : Fin n => γ i.succ) * N) % N := by rw [hsum]
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hγ 0)] at w245098
    rw [h0] at hsum
    have h1 : (w294808 N fun i : Fin n => β i.succ) = w294808 N fun i : Fin n => γ i.succ :=
      Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hsum)
    have h2 := ih _ _ (fun i => hβ i.succ) (fun i => hγ i.succ) h1
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      exact congrFun h2 j

private theorem w621903 {h : ℕ} (P : (Fin h → ℕ) → Prop) (r N : ℕ)
    (hex : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧ P β) :
    ∃ β₀ : Fin h → ℕ, (∑ i, β₀ i = r) ∧ P β₀ ∧
      ∀ β : Fin h → ℕ, (∑ i, β i = r) → P β → w294808 N β₀ ≤ w294808 N β := by
  classical
  obtain ⟨β₁, hβ₁, hP₁⟩ := hex
  obtain ⟨β₀, hmem, w159613⟩ := Finset.exists_min_image
    ((w906127 h r).filter P) (w294808 N)
    ⟨β₁, Finset.mem_filter.mpr ⟨(w176719 β₁).mpr hβ₁, hP₁⟩⟩
  rw [Finset.mem_filter, w176719] at hmem
  exact ⟨β₀, hmem.1, hmem.2, fun β hβ w487440 =>
    w159613 β (Finset.mem_filter.mpr ⟨(w176719 β).mpr hβ, w487440⟩)⟩

private theorem w798114 {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) (F : ι → R) (a : ι) (ha : a ∈ t) (hFa : F a ∉ I)
    (w220781 : ∀ b ∈ t, b ≠ a → F b ∈ I) : (∑ b ∈ t, F b) ∉ I := by
  intro hsum
  refine hFa ?_
  have h1 : (∑ b ∈ t.erase a, F b) ∈ I :=
    Ideal.sum_mem _ fun b hb => w220781 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : F a + ∑ b ∈ t.erase a, F b = ∑ b ∈ t, F b := Finset.add_sum_erase t F ha
  have h3 := sub_mem hsum h1
  rw [← h2, add_sub_cancel_right] at h3
  exact h3

private theorem w163974 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {r s : ℕ} {f g : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (w581550 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1))
    (hg : g ∈ IsLocalRing.maximalIdeal R ^ s)
    (hng : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) :
    f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) := by
  have w090327 : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧
      w889661 D β f ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine w581550 ((w136670 x D hx hD w065424 hunit r hf).mpr ?_)
    intro β hβ
    exact hcon β ((w176719 β).mp hβ)
  have w631707 : ∃ γ : Fin h → ℕ, (∑ i, γ i = s) ∧
      w889661 D γ g ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine hng ((w136670 x D hx hD w065424 hunit s hg).mpr ?_)
    intro γ hγ
    exact hcon γ ((w176719 γ).mp hγ)
  obtain ⟨β₀, w322525, w722949, w430015⟩ := w621903
    (fun β => w889661 D β f ∉ IsLocalRing.maximalIdeal R) r (r + s + 1) w090327
  obtain ⟨γ₀, w534557, w979846, w645962⟩ := w621903
    (fun γ => w889661 D γ g ∉ IsLocalRing.maximalIdeal R) s (r + s + 1) w631707
  obtain ⟨α, hα⟩ : ∃ α : Fin h → ℕ, ∀ i, α i = β₀ i + γ₀ i := ⟨_, fun _ => rfl⟩
  have w213338 : ∑ i, α i = r + s := by
    have hc : ∑ i, α i = ∑ i, (β₀ i + γ₀ i) := Finset.sum_congr rfl fun i _ => hα i
    rw [hc, Finset.sum_add_distrib, w322525, w534557]
  have hbase : w294808 (r + s + 1) α
      = w294808 (r + s + 1) β₀ + w294808 (r + s + 1) γ₀ := by
    rw [← w216944]
    exact congrArg (w294808 (r + s + 1)) (funext hα)
  intro hmem
  have hfg : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  have w036682 := (w136670 x D hx hD w065424 hunit (r + s) hfg).mp hmem
    α ((w176719 α).mpr w213338)
  have hsub := w634598 D (IsLocalRing.maximalIdeal R) r s α w213338 hf hg
  have hT := sub_mem w036682 hsub
  rw [sub_sub_cancel] at hT
  refine (w798114 _ _ β₀ ?_ ?_ ?_) hT
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, w322525⟩
    have := hα i
    omega
  · have w458507 : (fun i => α i - β₀ i) = γ₀ := by
      funext i
      have := hα i
      omega
    rw [w458507]
    have w076920 : (∏ i, (α i).choose (β₀ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine (Nat.choose_pos ?_).ne'
      have := hα i
      omega
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (((hunit _ (Nat.one_le_iff_ne_zero.mpr w076920)).mul
        (IsLocalRing.notMem_maximalIdeal.mp w722949)).mul
        (IsLocalRing.notMem_maximalIdeal.mp w979846))
  · intro β w034343 w404728
    rw [Finset.mem_filter, Fintype.mem_piFinset] at w034343
    obtain ⟨w024936, w343979⟩ := w034343
    have w054397 : ∀ i, β i ≤ α i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (w024936 i))
    by_cases w869464 : w889661 D β f ∈ IsLocalRing.maximalIdeal R
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ w869464)
    · have w895078 : w294808 (r + s + 1) β₀ ≤ w294808 (r + s + 1) β := w430015 β w343979 w869464
      have w144491 : ∀ i, β i < r + s + 1 := by
        intro i
        have h1 : β i ≤ r := by
          rw [← w343979]
          exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have w719558 : ∀ i, β₀ i < r + s + 1 := by
        intro i
        have h1 : β₀ i ≤ r := by
          rw [← w322525]
          exact Finset.single_le_sum (f := β₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have w713276 : w294808 (r + s + 1) β₀ ≠ w294808 (r + s + 1) β := fun heq =>
        w404728 (w623436 (r + s + 1) (by omega) h β β₀ w144491 w719558 heq.symm)
      have hstrict : w294808 (r + s + 1) β₀ < w294808 (r + s + 1) β :=
        lt_of_le_of_ne w895078 w713276
      have w227450 : ∑ i, (α i - β i) = s := by
        have h1 : ∑ i, ((α i - β i) + β i) = ∑ i, α i :=
          Finset.sum_congr rfl fun i _ => by
            have := w054397 i
            omega
        rw [Finset.sum_add_distrib, w343979, w213338] at h1
        omega
      have hsplit : w294808 (r + s + 1) β + w294808 (r + s + 1) (fun i => α i - β i)
          = w294808 (r + s + 1) α := by
        rw [← w216944]
        exact congrArg (w294808 (r + s + 1)) (funext fun i => by
          show β i + (α i - β i) = α i
          have := w054397 i
          omega)
      have w248667 : w294808 (r + s + 1) (fun i => α i - β i) < w294808 (r + s + 1) γ₀ := by
        omega
      have hgmem : w889661 D (fun i => α i - β i) g ∈ IsLocalRing.maximalIdeal R := by
        by_contra w606127
        exact absurd (w645962 _ w227450 w606127) (by omega)
      exact Ideal.mul_mem_left _ _ hgmem

theorem w833500 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (f g : R) :
    w095171 (f * g) = w095171 f + w095171 g := by
  by_cases w029106 : f = 0
  · subst w029106
    rw [zero_mul, w792660]
    exact le_antisymm le_self_add le_top
  · by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero, w792660]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (w263299 w029106)
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (w263299 hg0)
      have hfr : f ∈ IsLocalRing.maximalIdeal R ^ r := (w322495 f r).mp (le_of_eq hr)
      have w044520 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (w322495 f (r + 1)).mpr hc
        rw [← hr] at hle
        have w083233 : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have hgs : g ∈ IsLocalRing.maximalIdeal R ^ s := (w322495 g s).mp (le_of_eq hs)
      have hgn : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (w322495 g (s + 1)).mpr hc
        rw [← hs] at hle
        have w083233 : s + 1 ≤ s := by exact_mod_cast hle
        omega
      have h1 : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hfr hgs
      have h2 : f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        w163974 x D hx hD w065424 hunit hfr w044520 hgs hgn
      rw [w712139 h1 h2, ← hr, ← hs]
      exact Nat.cast_add r s

theorem w515673 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I J : Ideal R) :
    w770989 (I * J) = w770989 I + w770989 J := by
  by_cases hI : I = ⊥
  · subst hI
    have w367314 : (⊥ : Ideal R) * J = ⊥ := by
      refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
      intro a ha b _
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, zero_mul]
    rw [w367314, w501521]
    exact le_antisymm le_self_add le_top
  · by_cases w513829 : J = ⊥
    · subst w513829
      have w367314 : I * (⊥ : Ideal R) = ⊥ := by
        refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
        intro a _ b hb
        rw [Ideal.mem_bot] at hb ⊢
        rw [hb, mul_zero]
      rw [w367314, w501521]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := w286493 hI
      obtain ⟨s, hs⟩ := w286493 w513829
      have w988636 : I ≤ IsLocalRing.maximalIdeal R ^ r :=
        (w620079 I r).mp (le_of_eq hr.symm)
      have hJs : J ≤ IsLocalRing.maximalIdeal R ^ s :=
        (w620079 J s).mp (le_of_eq hs.symm)
      have hIn : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (w620079 I (r + 1)).mpr hc
        rw [hr] at hle
        have w083233 : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have w108903 : ¬ J ≤ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (w620079 J (s + 1)).mpr hc
        rw [hs] at hle
        have w083233 : s + 1 ≤ s := by exact_mod_cast hle
        omega
      obtain ⟨a, haI, han⟩ : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        by_contra hc
        push Not at hc
        exact hIn fun y hy => hc y hy
      obtain ⟨b, w841186, w872332⟩ : ∃ b ∈ J, b ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        by_contra hc
        push Not at hc
        exact w108903 fun y hy => hc y hy
      have hmul : a * b ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        w163974 x D hx hD w065424 hunit (w988636 haI) han (hJs w841186) w872332
      have h1 : ¬ I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s + 1) := fun hc =>
        hmul (hc (Ideal.mul_mem_mul haI w841186))
      have h2 : I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mono w988636 hJs
      rw [w204189 h2 h1, hr, hs]
      exact Nat.cast_add r s

theorem w039171 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (w065424 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I : Ideal R) (c : ℕ) :
    w770989 (I ^ c) = (c : ℕ∞) * w770989 I := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, w358977]
    simp
  | succ c ih =>
    rw [pow_succ, w515673 x D hx hD w065424 hunit, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end w947660
