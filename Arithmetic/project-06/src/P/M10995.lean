module
public import P.M81788

@[expose] public section

open w387988 UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace w461327.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem w389279 {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem w424625 {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem w528742 {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (w389279 (natCast_mem O n)) (by
    have := w389279 h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem v241572 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨w528742 (n := 2) (by simp) (w048805 h).1, w528742 (n := 3) (by simp) (w048805 h).2.1,
    w528742 (Fact.out : p.Prime).ne_zero (w048805 h).2.2⟩
theorem w207612 {P : w196953} (c : P.c₄ ∈ O) : P.c₆ ∈ O := w103971 (n := 2) (by simp) (by
  rw [← w014286, w309507]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem w950517 (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : w949631 τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : w532075 p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := w121997 τ
  have c := w103971 (n := 3) (by simp) (w309507 P ▸ c)
  rw [w310122]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (w207612 c)) (w381392 h c ha)
theorem w855235 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, v241572 h, mul_one]

theorem w550810 (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : w196953} (w905775 : O.valuation P.c₄ = 1)
    (w550517 : O.valuation P.c₆ = 1) {τ : ℍ} (hj : w949631 τ ∈ O) {N : w892617 p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (w532075 p (N *ᵥ a) τ - w532075 p a P.τ ^ l) ≤ ε) :
    O.valuation (w949631 τ - w949631 P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (w389279 c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have w372653 : w949631 P.τ ∈ O := w309507 P ▸ pow_mem (w424625 w905775.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, w950517 h hj (nz ha)⟩ = f ⟨_, w950517 h w372653 ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), w287700 p (f ⟨_, w372653⟩) (f ⟨_, w950517 h w372653 h1⟩)
      (f ⟨_, w950517 h w372653 h2⟩) (f ⟨_, w950517 h w372653 h3⟩) (f ⟨_, w950517 h w372653 h4⟩) ∧ w287700 p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, w950517 h w372653 h1⟩) (f ⟨_, w950517 h w372653 h2⟩) (f ⟨_, w950517 h w372653 h3⟩) (f ⟨_, w950517 h w372653 h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨w287700.map f (Subtype.ext (w072722 _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := w072722 τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact w287700.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (w653044 r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := w895774 h (w424625 w905775.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (w389279 (sub_mem (w381392 h (w424625 w905775.le) (n 1 (by simp))) (w381392 h (w424625 w905775.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, w950517 h w372653 (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, w950517 h w372653 (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, w372653⟩ * (⟨_, w372653⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (w532075 p _ _ - w532075 p _ _) * (w949631 _ * (w949631 _ - 1728))) = 1
    rw [w014286, w309507, w310122, w310122, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, v241572 h, w905775, w550517, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem w230297 {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem v761929 {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (w277002 : b ≠ 0) (ha : a ^ 3 = w949631 τ) (hb : b ^ 2 = w949631 τ - 1728) :
    ∃ Q : w196953, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := w121997 τ
  rw [w014286] at hb
  rw [w309507] at ha
  have u := w714672 P
  have w033666 : w235363 P.τ = P.c₄ * P.u ^ 2 := by simp only [w196953.c₄]; field_simp
  have w727708 : w325411 P.τ = P.c₆ * P.u ^ 3 := by simp only [w196953.c₆]; field_simp
  have w809400 : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have w539055 : P.c₆ ≠ 0 := fun z => w277002 (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.w739387]; field_simp; grind
  · rw [w196953.c₄, w033666]; field_simp; grind
  · rw [w196953.c₆, w727708]; field_simp; grind

theorem w503539 {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem w479434 {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem w074034 (h : (6 * p : ℂ)⁻¹ ∈ O) {P : w196953} (w905775 : O.valuation P.c₄ = 1) (w550517 : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (w949631 τ - w949631 P.τ) < 1) : ∃ Q : w196953, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (w949631 τ - w949631 P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (w949631 τ - w949631 P.τ) := by
  obtain ⟨a, ha, w173738⟩ := w230297 (n := 3) (by simp) (w309507 P ▸ hj)
  obtain ⟨b, hb, nb⟩ := w230297 (O := O) (n := 2) (c := P.c₆) (t := w949631 τ - 1728) (by simp) (by
    rwa [← w014286, sub_sub_sub_cancel_right])
  have w026888 := w503539 w905775 w173738
  have ub := w503539 w550517 nb
  obtain ⟨Q, e, rfl, rfl⟩ := v761929 (fun z => by simp [z] at w026888) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, w309507, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      w503539 (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, v241572 h, w905775, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ w026888.le w905775.le) w905775.le)).trans_lt w173738
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : w949631 τ - w949631 P.τ = _), ← hb, w014286, sq_sub_sq, map_mul,
      w503539 (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, v241572 h, w550517, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem v807956 (Φ : w389865) (hl : l.Prime) (w911673 : ¬l ∣ 6 * p) (w161593 : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : w196953} (w905775 : O.valuation P.c₄ = 1) (w550517 : O.valuation P.c₆ = 1) (w004264 : O.valuation P'.c₄ = 1)
    (w106743 : O.valuation P'.c₆ = 1) {M : w892617 p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (w532075 p (M *ᵥ a) P'.τ - w532075 p a P.τ ^ l) < 1)
    (hj : O.valuation (w949631 P'.τ - w949631 P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (w949631 (w932128 l B P.τ) - w949631 P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (w949631 (w932128 l B P.τ) - w949631 P'.τ) < 1 ∧ ∃ (Q : w196953) (X : w935529), w891620 X P.τ Q.τ ∧
        X.det = l ∧ v040221 p X = M ∧ w949631 Q.τ = w949631 (w932128 l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (w949631 Q.τ - w949631 P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (w949631 Q.τ - w949631 P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ w532075 p a Q.τ = w532075 p b (w932128 l B P.τ) := by
  have w372653 : w949631 P.τ ∈ O := w309507 P ▸ pow_mem (w424625 w905775.le) 3
  have w702372 : (l : ZMod p) ≠ 0 := fun z => w911673 (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have w187344 : ∀ B, (v040221 p (w893473 l B)).det = l := fun B => by rw [H.w019863, (w258025 hl.pos B P.τ).2]; simp
  have nz : ∀ {N : w892617 p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ w702372) z)
  have w481528 := w557347 Φ hl w372653
  obtain ⟨u, hu, g⟩ := w630204 (O := O) (fun B a => w532075 p a P.τ ^ l - w532075 p (v040221 p (w893473 l B) *ᵥ a) (w932128 l B P.τ))
    (univ.filter (· ≠ 0))
  have k := w389279 (w016743 hl w911673 (w424625 w905775.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * w532075 p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (w950517 h w372653 (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (w532075 p a P.τ ^ l - w532075 p (v040221 p (w893473 l B) *ᵥ a) (w932128 l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, w437322, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, w532075, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (w532075 p (v040221 p (w893473 l B) *ᵥ a) (w932128 l B P.τ) - w532075 p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (w949631 (w932128 l B P.τ) - w949631 P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (w949631 P.τ ^ l)]
    exact Valuation.map_sub_le _ (w550810 hl h w905775 w550517 (w481528 B) (w187344 B ▸ w702372) (max_lt b w161593) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt w161593⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) w161593)
  have w542239 : IsUnit (v040221 p (w893473 l B)).det := (w187344 B ▸ w702372).isUnit
  obtain ⟨γ, hγ⟩ := v752461.w871771 (Fact.out : p.Prime).pos (M := M * (v040221 p (w893473 l B))⁻¹) (by
    rw [det_mul, hM, ← w187344 B, ← det_mul, mul_nonsing_inv _ w542239, det_one])
  have w717726 : v040221 p γ.1 * v040221 p (w893473 l B) = M := by rw [v040221, hγ, nonsing_inv_mul_cancel_right _ _ w542239]
  have w626790 := ((w793698.1.2 (w932128 l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, w862949, w330112⟩ := w074034 h w004264 w106743 (w626790 ▸ t1)
  refine ⟨t1, Q, γ.1 * w893473 l B, e ▸ H.w528651 (H.w919259 γ _) (w258025 hl.pos B _).1,
    by rw [det_mul, γ.2, (w258025 hl.pos B P.τ).2, one_mul], (H.w574632 _ _ _).trans w717726, e ▸ w626790, e ▸ w862949, e ▸ w330112,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ w702372).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : w532075 p (M *ᵥ a) Q.τ = w532075 p (v040221 p (w893473 l B) *ᵥ a) (w932128 l B P.τ) := by
    rw [w532075, w532075, e, ← w717726, ← mulVec_mulVec, w478533.2.1]
  refine ⟨?_, _, nz (w187344 B) a0, ex⟩
  rw [w626790] at w862949 w330112
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := w503539 w004264 (w862949 ▸ t1)
  have w287050 := w503539 w106743 (w330112 ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, w855235 h, one_mul]
    exact (mul_le_of_le_one_left' (w389279 (w381392 h (w424625 w004264.le) ha))).trans_lt (w479434 u4.le w106743.le (w862949 ▸ t1) (w330112 ▸ t1)))
  rw [← ex, w310122 Q, w310122 P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, w855235 h, u4, w287050, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end w461327.I
