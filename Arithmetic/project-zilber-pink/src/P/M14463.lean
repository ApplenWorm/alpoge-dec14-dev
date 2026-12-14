module
public import P.M39887
public import P.M59360

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure w036615 (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : v973332 dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem w400189 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : w889322 K A (v973332 dep → ℕ)} {D : ℕ} {n : v973332 dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem w036615.v027533 (h : w036615 p F D n) (β : v973332 dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.v027533 w691656 (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem w036615.v534788 (h : w036615 p F D n) (β : v973332 dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.v027533 β i _)

variable (p c) in
def w061942 (D : ℕ) (n : v973332 dep → ℕ → A) (β : v973332 dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, w360443 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem w036615.w901788 (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) (z : ℤ) :
    w061942 p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : w038336 fun (m : ℕ) (w : v973332 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (w824084 D β.1.2), hw.2⟩)
    (F.v459462 hR _ fun i _ => ?_)
  refine w336014 hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.v027533 β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem w036615.w107263 (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * w061942 p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), w360443 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, w360443 c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      w061942 p c D n β z = 1 := by
    rw [w061942, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact w100237 hc (w400189 K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.v534788 β (i := i) (k := 0) (by omega)
  rw [h0, w234910 hc.zero]

omit [Fintype ι] in
theorem w036615.v642840 (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      w360443 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      v779542 (S := K) hc.zero (w549482 (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    w510832 K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [w510832 K hc.zero (Nat.lt_succ_self _),
    h.v534788 β (i := D + k) (k := β.1.2) (by omega)]
  exact v779542 hc.zero (w549482 _)

variable (p) in
def shift (D : ℕ) : v174850 dep →+ (v973332 dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def w140197 : Finset (Σ _ : v973332 dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem w420307 {a : Σ _ : v973332 dep, ℕ} : a ∈ w140197 dep ↔ a.2 ≤ a.1.1.2 := by
  rw [w140197, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def w532367 (D : ℕ) (n : v973332 dep → ℕ → A) : v129527 A dep :=
  ∏ a ∈ w140197 dep, v236714 p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem w036615.w916649 (h : w036615 p F D n) (β : v973332 dep) (e : ℕ) :
    n β (D + e) ∈ (F.v663963 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem w036615.w226206 (h : w036615 p F D n) (β : v973332 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.v663963 (shift p D)).G (w145762 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.v663963 _).mono (fun _ hs => by rw [hs]; exact w273482 β hk) (h.w916649 β _)

omit [Fintype ι] [CharP K p] in
theorem w036615.nil' (h : w036615 p F D n) (β : v973332 dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem w036615.w061486 (h : w036615 p F D n) (hc : w653020 p c) : w190906 p (w532367 p c D n) :=
  w330876 _ fun a _ => w103947 hc (w400189 K) _ _ (h.nil' a.1 _)

theorem w036615.w594841 (h : w036615 p F D n) (u : ι → ℕ) :
    w322549 p K (w532367 p c D n) u ≤ (F.v663963 (shift p D)).G (w145762 p u) := by
  have hg : (F.v663963 (shift p D)).v897839 (fun I => w145762 p (w731930 p I)) (w532367 p c D n) :=
    w889322.v897839.v227210 (w015320 w877300) _
      fun a ha => w732362 (w400189 K) w877300 (h.w226206 a.1 (w420307.1 ha))
  rw [w322549, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem w036615.w990030 (h : w036615 p F D n) (hc : w653020 p c) (z : ι → ℤ) :
    ev A dep (w664217 p A z) (w532367 p c D n) =
      ∏ β : v973332 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        w360443 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [w532367, map_prod, w140197, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => w360443 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [w299789 (w400189 K), w421609 hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem w036615.w058716 (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) (hl : 0 < dep β.1.1) :
    (w532367 p c D n).coeff (Finsupp.single (v958399 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.v663963 (shift p D)).G (w875984 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : v973332 dep, ℕ) ∈ w140197 dep := w420307.2 le_rfl
  have key : (w532367 p c D n).coeff _ - _ ∈ _ :=
    w595270 hc (w400189 K) w877300 w007495 (w140197 dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.w226206 a.1 (w420307.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨w713276, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := w420307.1 hk
  dsimp only
  split_ifs with w051187
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := w051187
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => w713276 (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.v663963 _).mono (fun s hs => ?_) (h.w916649 γ _)
    rw [hs, w875984, Finsupp.degree_single, ← he, ← hl']
    exact ⟨w273482 γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end w357961.w560388.w846893.w458571
