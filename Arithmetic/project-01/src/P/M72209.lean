import Mathlib
import P.M25018
import P.M59773
import P.M52925
import P.M09811

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w868203

open w733392.w556726 w733392.w556726.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def w659146 (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem w465881 (f : MvPowerSeries (Fin m) ℂ) : w659146 f 0 = f := by
  funext d
  simp [w659146]

theorem w856675 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ w542968 m) : w659146 f m = 0 := by
  funext d
  simp only [w659146]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [w542968, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem w770203 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ w659146 f j - w659146 f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [w659146]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem w896166 (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem w546601 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ w542968 m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => w770203 f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (w659146 f j - w659146 f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => w659146 f j - w659146 f (j + 1)) m,
      Finset.sum_range_sub', w465881, w856675 f hf, sub_zero]
  · rw [← w896166, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [w659146]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem w917705 (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ w542968 m := by
  simp [w542968, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem w776963 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ w542968 m)
    (w745081 : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ w542968 m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := w546601 f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (w917705 j) ?_
  simp only [w542968, RingHom.mem_ker]
  rw [hq j, w745081 j]

theorem w739719 (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : w542968 m ≤ H ⊔ w542968 m ^ 2) :
    ∀ k : ℕ, w542968 m ≤ H ⊔ w542968 m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc w542968 m ≤ H ⊔ w542968 m ^ 2 := h2
      _ = H ⊔ w542968 m * w542968 m := by rw [pow_two]
      _ ≤ H ⊔ w542968 m * (H ⊔ w542968 m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (w542968 m * H ⊔ w542968 m * w542968 m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ w542968 m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem w961454 (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem w012505 {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have w694113 : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [w694113]
  have w033666 : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [w033666, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : v885827 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem v757049 (L : List (Fin m)) (b : w704041) :
    (L.foldr (fun j g => (⇑(Λ.w269440 (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem w540808 (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : w704041) :
    (L.foldr (fun j g => (⇑(Λ.w269440 (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.w269440 (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases w394241 : k ∈ L
      · rw [if_pos w394241, if_pos (List.mem_cons_of_mem _ w394241)]
      · rw [if_neg w394241, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact w394241 hk

theorem w625811 (w : Fin 4 → ℂ) (b : w704041) :
    MvPowerSeries.constantCoeff (w254189 Λ u w b) = MvPolynomial.aeval (Λ.v034202 w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [w254189, w283498, w416677, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [v757049]
  simp

theorem w213662 (w : Fin 4 → ℂ) (b : w704041) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (w254189 Λ u w b) =
      MvPolynomial.aeval (Λ.v034202 w) (Λ.w269440 (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [w254189, w283498, w416677, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [w540808 Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem w018802 (w : Fin 4 → ℂ) (a b : w704041) (c : ℕ) :
    w254189 Λ u w (a * b ^ c) = w254189 Λ u w a * w254189 Λ u w b ^ c := by
  show w649762.w832008 _ _ (a * b ^ c) =
    w649762.w832008 _ _ a * w649762.w832008 _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : v885827 l)

theorem w172376 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.v034202 z (Fin.castAdd 4 i) = Λ.v617636 i (z i) := by
  unfold v885827.v034202
  exact Fin.addCases_left _

theorem w722386 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.v034202 z (Fin.natAdd 4 i) = Λ.v325544 i (z i) := by
  unfold v885827.v034202
  exact Fin.addCases_right _

theorem w010956 (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.w683382 i).lattice) :
    Λ.v617636 i (x + t) = Λ.v617636 i x := by
  simp only [v885827.v617636]
  rw [PeriodPair.weierstrassP_add_coe (Λ.w683382 i) x ⟨t, ht⟩]

theorem w194972 (hinj : w364085) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def w591434 (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal w704041) {J : Finset (Fin 4)} (h : IsCompl (v799669 J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem w491588 (hV0 : ∀ (i : Fin 4) (c : ℂ), w139685 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = g) (hG : v893965 Λ p J Γ p1) (hla : la ∈ Λ.w156585)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ w591434 (la - γ) γ p1 Γ i)
    (hφ : w139685 i - MvPolynomial.C (Λ.v617636 i t) ∈ p) : t ∈ (Λ.w683382 i).lattice := by
  have hw := hV0 i _ hφ
  have w119982 : ∀ g ∈ Γ, g i ∈ (Λ.w683382 i).lattice := by
    intro g hg
    obtain ⟨la', w771293, rfl⟩ := hΓ g hg
    have h0 := hw _ (w158376 h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact w771293 i (Set.mem_univ i)
  have w961853 : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (w158376 h la).2)
  have w075378 : γ i ∈ (Λ.w683382 i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at w961853
    rw [← w961853]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [w591434, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [w961853, neg_zero]
    exact (Λ.w683382 i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, w010956 Λ i _ _ w075378]
    · rw [hp1 hi, add_zero]
      exact w075378
  · exact (Λ.w683382 i).lattice.sub_mem w075378 (w119982 g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, w010956 Λ i _ _ ((Λ.w683382 i).lattice.add_mem w075378 (w119982 g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.w683382 i).lattice.add_mem w075378 (w119982 g hg)

open Classical in
def v236714 (i : Fin 4) (t : ℂ) : w704041 :=
  if w139685 i - MvPolynomial.C (Λ.v617636 i t) ∈ p then 1 else w139685 i - MvPolynomial.C (Λ.v617636 i t)

def w188036 : w704041 := ∏ i : Fin 4, ∏ t ∈ w591434 (la - γ) γ p1 Γ i, v236714 Λ p i t

theorem w039181 [p.IsPrime] : w188036 Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold v236714 at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem v207764 (hV0 : ∀ (i : Fin 4) (c : ℂ), w139685 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = g) (hG : v893965 Λ p J Γ p1) (hla : la ∈ Λ.w156585)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (w188036 Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.w683382 i).lattice)
    (hx : ∀ i, Λ.v617636 i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ w591434 (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.w683382 i).lattice := by
  intro i t ht hmem
  unfold w188036 at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold v236714 at h2
  split_ifs at h2 with hφ
  · have w262778 := w491588 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.w683382 i).lattice.add_mem hmem w262778
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.v617636 i (z' i) = Λ.v617636 i t := by
      have := w010956 Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [w139685, ← hx i, e1]

theorem lift (hon : w301899) (w312436 : w177493 Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.w683382 i).lattice) ∧ Λ.v034202 z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.w683382 i).lattice ∧
      PeriodPair.weierstrassP (Λ.w683382 i) z = P (Fin.castAdd 4 i) + v150566 l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.w683382 i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (w312436 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, w491099, w139685, MvPolynomial.aeval_X, v885827.w249014, w069397, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.w683382 i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [w172376]
    simp only [v885827.v617636, (hz' i).2.1]
    ring
  · rw [w722386]
    simp only [v885827.v325544, (hz' i).2.2]
    ring

theorem w965559 {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem v566686 (w563910 : w929137) (hinj : w364085) (hon : w301899)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), w139685 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = g) (hG : v893965 Λ p J Γ p1) (w312436 : w177493 Λ ≤ p)
    (hla : la ∈ Λ.w156585) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (w681963 : MvPolynomial.aeval P (w188036 Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, w668408 Λ p J Γ p1 z ∧ Λ.v034202 (z + γ) = P := by
  obtain ⟨z', w353824, hψ⟩ := lift Λ p hon w312436 P hP
  have hx : ∀ i, Λ.v617636 i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, w172376]
  have hav := v207764 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P w681963 z' w353824 hx
  have w012497 : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (w158376 h la).2
  have w564429 : ∀ i, la i ∈ (Λ.w683382 i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ w591434 (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have w066881 : ∀ i, γ i + p1 i ∈ w591434 (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have w894543 : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ w591434 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have w258653 : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ w591434 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have w179759 : w815209 Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have w064906 : z' ∈ w381933 Λ p := ⟨w353824, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have w525928 := w563910 l Λ p z' (la - γ) w064906 w012497 w179759
  have w337609 : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : w815209 Λ (z' - γ) := by
    intro i hi
    apply w179759 i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.w683382 i).lattice.add_mem hi (w564429 i)
  have hfp : w815209 Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (w066881 i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [w337609, w902162 Λ _ _ (Λ.w156585.neg_mem hla)]
    exact w525928.2 b hb
  · intro i hi
    apply hav i _ (w894543 i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.w683382 i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.w683382 i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.w683382 i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.w683382 i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.w683382 i) (p1 i + g i) := by
      simp only [v885827.v617636] at heq
      linear_combination -heq
    rcases w194972 hinj (Λ.w683382 i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (w258653 i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (w894543 i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem w517306 (w563910 : w929137) (hinj : w364085) (hon : w301899) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), w139685 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = g) (hG : v893965 Λ p J Γ p1) (w312436 : w177493 Λ ≤ p)
    (hla : la ∈ Λ.w156585) (hγ : proj h la = γ) (e : w704041) (he : e ∉ p) (q : w704041)
    (hq : ∀ z, w668408 Λ p J Γ p1 z → MvPolynomial.aeval (Λ.v034202 (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.v034202 (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * w188036 Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (w188036 Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := v566686 Λ p h Γ p1 γ la w563910 hinj hon hV0 hΓ hG w312436 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.v034202 (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (w039181 Λ p Γ p1 γ la)
  · exact h1

theorem w362170 {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : w704041) (s : Finset (Fin m)) :
    Λ.w269440 (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.w269440 (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.w131771]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.w493598, Derivation.add_apply, Z.w867374,
      Derivation.smul_apply, ih]

end Points

end

end w733392.w556726.w868203

namespace w733392.w556726

open w733392.w556726.Z w733392.w556726.w868203

theorem w834403 : Z.w124077 := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime w312436 w988636 he hep _ hm hu hli hΓ hG γ w468408 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ w468408
  have hV0 := w092262 hinj l Λ p hprime w312436
  have hc : 1 ≤ c := by
    by_contra hc0
    have w697155 : c = 0 := by omega
    subst w697155
    apply he
    apply w988636
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := w517306 Λ p h Γ p1 γ la w151180 hinj hon hV0 hΓ hG w312436 hla hγ e he
  let w422601 : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ w668408 Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.v034202 (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.v034202 (z + γ)) (Λ.w269440 (u j) b)}
  have w477261 : Submodule.span ℂ w422601 = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, w375141⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr w713276) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have w900999 : (∑ j, cc j • u j) ∈ v799669 J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have w503449 : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz w134867 => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.v034202 (z + γ)) (Λ.w269440 (u j) b)) ∈ w422601 :=
        ⟨b, z, hb, hz, w134867, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.v034202 (z + γ)) (Λ.w269440 (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [w375141] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [w362170, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have w619794 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ w900999 w503449
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc w619794
    apply w029106
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, w148938, w711618⟩ := exists_linearIndependent ℂ w422601
  have : Finite B := w711618.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := w711618.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose w128421 w476996 w917417 w808970 w134867 hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => w254189 Λ u (w476996 x + γ) (w128421 x)
  have w767044 : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [w625811]
    have := w513722 Λ w151180 p h (w476996 x) la hla (w808970 x).1
      (by rw [hγ]; exact ((w808970 x).2.2 γ w468408).1) (w128421 x) (w917417 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : w542968 m ≤ H ⊔ w542968 m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := w546601 f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have w977828 : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, w148938, w477261]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp w977828
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ w542968 m ^ 2 := by
      refine w776963 _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, w767044,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, w213662, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := w739719 H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ w026291 Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : w254189 Λ u (w476996 x + γ) (e * w128421 x ^ c) ∈ w026291 Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨w476996 x, e * w128421 x ^ c, w808970 x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (w917417 x) c)),
        rfl⟩
    rw [w018802] at hmem
    have hu' : IsUnit (w254189 Λ u (w476996 x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, w625811]
      exact Ne.isUnit (w134867 x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc w542968 m ^ (4 * c) ≤ (H ⊔ w542968 m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ w542968 m ^ k := w961454 H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ w542968 m ^ k := by
      refine sup_le_sup_right (w012505 hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ w026291 Λ F n p J Γ p1 u γ ⊔ w542968 m ^ k := sup_le_sup_right hgen _

end w733392.w556726
