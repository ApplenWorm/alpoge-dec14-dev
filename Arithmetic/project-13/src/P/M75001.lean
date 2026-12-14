import P.M72512
import P.M23272

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w650876

private def w025408 (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S)
    (ω : (v973332 fun _ : κ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section w895908
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : κ => m + 1) → ℤ}

omit [Fact p.Prime] in
private theorem w025408.v034485 (hΦ : Monotone Φ) {γ γ' : ℤ}
    {a : WittVector p (v129527 S fun _ : κ => m + 1)}
    (h : w025408 p m Φ ω γ a) (hγ : γ' ≤ γ) : w025408 p m Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (h j hj I)

private theorem w025408.v665726 (γ : ℤ) :
    w025408 p m Φ ω γ (0 : WittVector p (v129527 S fun _ : κ => m + 1)) :=
  fun j _ I => by simp

private theorem w025408.v122109 (h1 : (1 : S) ∈ Φ 0) :
    w025408 p m Φ ω 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos p _ j hj]
    simp

private theorem w025408.pow (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, w025408 p m Φ ω γ a → w025408 p m Φ ω γ' b →
        w025408 p m Φ ω (γ + γ') (a * b))
    {γ : ℤ} {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : w025408 p m Φ ω γ a) (n : ℕ) :
    w025408 p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using w025408.v122109 h1
  | succ n ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih ha using 1
    push_cast
    ring

private theorem w025408.v227210 (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ γ γ' a b, w025408 p m Φ ω γ a → w025408 p m Φ ω γ' b →
        w025408 p m Φ ω (γ + γ') (a * b))
    {ι : Type} (s : Finset ι) (γ : ι → ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, w025408 p m Φ ω (γ i) (f i)) :
        w025408 p m Φ ω (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w025408.v122109 h1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hmul _ _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem w025408.v078602
    (w081924 : ∀ γ a b, w025408 p m Φ ω γ a → w025408 p m Φ ω γ b →
      w025408 p m Φ ω γ (a + b) ∧ w025408 p m Φ ω γ (-a))
    {ι : Type} (s : Finset ι) (γ : ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, w025408 p m Φ ω γ (f i)) : w025408 p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w025408.v665726 γ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w081924 _ _ _ (h i (Finset.mem_insert_self _ _))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).1

private theorem w025408.eval₂ (hΦ : Monotone Φ) (h1 : (1 : S) ∈ Φ 0)
    (w081924 : ∀ γ a b, w025408 p m Φ ω γ a → w025408 p m Φ ω γ b →
      w025408 p m Φ ω γ (a + b) ∧ w025408 p m Φ ω γ (-a))
    (hmul : ∀ γ γ' a b, w025408 p m Φ ω γ a → w025408 p m Φ ω γ' b →
        w025408 p m Φ ω (γ + γ') (a * b))
    {γ w230459 : ℤ} (q : MvPolynomial κ (WittVector p S))
    (hε : ∀ l, w025408 p m Φ ω w230459 (w317477 p (fun _ : κ => m + 1) S l))
    (hq : ∀ a ∈ q.support, w025408 p m Φ ω (γ - a.degree * w230459)
      (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) (q.coeff a))) :
    w025408 p m Φ ω γ (eval₂Hom (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1))
      (w317477 p (fun _ : κ => m + 1) S) q) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine w025408.v078602 w081924 _ _ _ fun a ha => ?_
  have hp := w025408.v227210 h1 hmul a.support (fun i => (a i : ℤ) * w230459) _ fun i _ =>
    w025408.pow h1 hmul (hε i) (a i)
  refine (hmul _ _ _ _ (hq a ha) hp).v034485 hΦ (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (a.degree : ℤ) = ∑ i ∈ a.support, (a i : ℤ) := by
    rw [show (a.degree : ℤ) = ((∑ i ∈ a.support, a i : ℕ) : ℤ) from rfl]
    push_cast
    rfl
  rw [this]
  ring

end w895908

section Lemmas
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem w995281 {S κ : Type} [CommRing S] (l : κ) {j : ℕ} (hj : j < m + 1) :
    (w317477 p (fun _ : κ => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : κ => m + 1) := by
  have h' : j ≤ m := by omega
  simp [w317477, h']
  rfl

private theorem w891024 {V : Type} (f : V → ℕ) (I : V →₀ ℕ) :
    ((Finsupp.weight f I : ℕ) : ℤ) = Finsupp.weight (fun v => (f v : ℤ)) I := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem w198637 {V : Type} {f f' : V → ℕ} (h : ∀ v, f v ≤ f' v) (I : V →₀ ℕ) :
    Finsupp.weight f I ≤ Finsupp.weight f' I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem w354739 {V : Type} (c : ℕ) (f : V → ℕ) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem v010248 {V : Type} (f : V → ℤ) (v : V) :
    Finsupp.weight f (Finsupp.single v 1) = f v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem w907543 {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I : v174850 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I =
      (index p m Γ I : ℤ) := by
  rw [index, w891024]
  congr 2
  funext v
  have w573381 := v.2
  simp only at w573381
  push_cast [Nat.cast_sub (show 2 * v.1.2 ≤ Γ by omega)]
  ring

omit [Fact p.Prime] in
private theorem w068403 {ι : Type} {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (I : v174850 fun _ : ι => m + 1) :
    2 * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [← w354739, index]
  refine w198637 (fun v => ?_) I
  have w573381 := v.2
  simp only at w573381
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fact p.Prime] in
private theorem w817618 {ι : Type} (I : v174850 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) I ≤
      m * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  rw [← w354739]
  refine w198637 (fun v => ?_) I
  have w573381 := v.2
  simp only at w573381
  exact Nat.mul_le_mul_right _ (by omega)

private theorem w239910 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (Q : w007973 K (m + 1) (σ ⊕ ν)) :
    w800910 p m x g Q = ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (shift p m x Q) := by
  have key := w968919 (K := K) ((ev S (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l))).restrictScalars K) (w300491.map C x + w317477 p _ S) Q
  rw [AlgHom.restrictScalars_apply] at key
  rw [shift, key, w800910]
  refine congrArg (fun f => f Q) (w480998 (p := p) (dep := fun _ : σ ⊕ ν => m + 1) (K := K)
      (S := v129527 S fun _ : σ ⊕ ν => m + 1) fun l => ?_)
  simp only [Pi.add_apply, w300491.map, map_add]
  congr 1
  · congr 1
    ext n
    simp [WittVector.map_coeff, ev]
  · refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, w995281 l i.2]
    exact (w695311 (K := S) (dep := fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) ⟨(l, i), i.2⟩).symm

private theorem w191003 {V W R : Type} [CommRing R] (f : V → MvPolynomial W R)
    (P : MvPolynomial V R)
    (I : W →₀ ℕ) :
    (aeval f P).coeff I = ∑ I' ∈ P.support,
        P.coeff I' * (aeval f (monomial I' (1 : R))).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = P.coeff I' • monomial I'
      (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul]

end Lemmas

section Core
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

private theorem w903802 {V R : Type} [CommSemiring R] (c : R) (f : V → R) (I : V →₀ ℕ) :
    Finsupp.weight (fun v => c * f v) I = c * Finsupp.weight f I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] [CharP K p] in
private theorem w864645 (η : w300491 p (σ ⊕ ν) (v129527 S fun _ : σ ⊕ ν => m + 1))
    (P : v129527 S fun _ : σ ⊕ ν => m + 1)
    (I : v174850 fun _ : σ ⊕ ν => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev K (fun _ : σ ⊕ ν => m + 1) η (monomial I' 1)).coeff I := by
  rw [ev, w191003]
  refine Finset.sum_congr rfl fun I' _ => ?_
  congr 2
  simp only [ev, aeval_monomial, map_one, one_mul]

private theorem w343409 (hSub : v697191) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hg : ∀ l, (g l).coeff 0 = 0)
    (I I' : v174850 fun _ : σ ⊕ ν => m + 1) (h : index p m Γ I < index p m Γ I') :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I = 0 := by
  classical
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else ⊤
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp [Φ, ha, show ¬ b < 0 by omega]
  have h1 : (1 : S) ∈ Φ 0 := by simp [Φ]
  have w705282 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    · simp [Φ, ha, hb, show ¬ a + b < 0 by omega]
  have hpos : ∀ {n : ℤ} (y : S), 0 ≤ n → y ∈ Φ n := fun y hn => by simp [Φ, not_lt.2 hn]
  let ω : (v973332 fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 w705282
  dsimp only at key
  obtain ⟨w081924, hmul, hsub⟩ := key
  have w500537 : ∀ l, w025408 p m Φ ω Γ
      (eval₂Hom (WittVector.map C) (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine w025408.eval₂ (w230459 := Γ) hΦ h1 w081924 hmul (g l) (fun l' j hj J => ?_)
        (fun a ha j hj J => ?_)
    · rw [w995281 l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with w513829
      · subst w513829
        refine hpos _ (le_of_eq ?_)
        erw [v010248]
        simp only [ω]
        push_cast [Nat.cast_sub (show 2 * j ≤ Γ by omega)]
        ring
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with w513829
      · subst w513829
        refine hpos _ ?_
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact (mem_support_iff.mp ha) (hg l)
        have w795580 : 1 ≤ a.degree := Nat.one_le_iff_ne_zero.mpr
            (by rwa [Ne, Finsupp.degree_eq_zero_iff])
        have w929348 : (Γ : ℤ) ≤ a.degree * Γ := by exact_mod_cast Nat.le_mul_of_pos_left Γ w795580
        have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
        rw [map_zero, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (Γ : ℤ)) _ w500537 I' I
  have w157360 : Finsupp.weight ω I = (index p m Γ I : ℤ) := by
    rw [index, w891024]
  rw [w157360, w907543 hΓ I'] at hmem
  simpa [Φ, show (index p m Γ I : ℤ) - index p m Γ I' < 0 by omega] using hmem

private theorem w436785 (w951566 : v748001.w800262) (hSub : v697191) {d : ℕ} {η : Type}
    (w : η → WittVector p S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (hgs : ∀ l a, w130144 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a))
    (I I' : v174850 fun _ : σ ⊕ ν => m + 1) :
    (ev K (fun _ : σ ⊕ ν => m + 1) (fun l => eval₂Hom (WittVector.map C)
      (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) (monomial I' 1)).coeff I ∈
      w714333 p K (m + 1) w ((d : ℝ) / p ^ m *
        (Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' :
              ℕ)) := by
  classical
  obtain ⟨hmono, h0, w602226, -⟩ := w951566 p K (m + 1) η S w
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : ℝ := (d : ℝ) / p ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  let Φ : ℤ → Submodule K S := fun n => if n < 0 then ⊥ else w714333 p K (m + 1) w (D * n)
  have hΦ : Monotone Φ := by
    intro a b hab
    by_cases ha : a < 0
    · simp [Φ, ha]
    · simp only [Φ, ha, show ¬ b < 0 by omega, if_false]
      exact hmono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hD0)
  have h1 : (1 : S) ∈ Φ 0 := by simpa [Φ] using h0
  have w705282 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ, ha]
    by_cases hb : b < 0
    · simp [Φ, hb]
    simp only [Φ, ha, hb, show ¬ a + b < 0 by omega, if_false]
    refine Submodule.mul_le.mpr fun y hy z hz => ?_
    have := w602226 _ _ y z hy hz
    rwa [← mul_add, ← Int.cast_add] at this
  have hpos : ∀ {n : ℤ} {y : S} {r : ℝ}, y ∈ w714333 p K (m + 1) w r → r ≤ D * n → 0 ≤ n →
      y ∈ Φ n := by
    intro n y r hy hr hn
    simp only [Φ, not_lt.2 hn, if_false]
    exact hmono hr hy
  let ω : (v973332 fun _ : σ ⊕ ν => m + 1) → ℤ := fun v => ((p ^ v.1.2 : ℕ) : ℤ)
  have key := hSub p m K S (σ ⊕ ν) Φ ω hΦ h1 w705282
  dsimp only at key
  obtain ⟨w081924, hmul, hsub⟩ := key
  have w500537 : ∀ l, w025408 p m Φ ω 0
      (eval₂Hom (WittVector.map C) (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) := by
    intro l
    refine w025408.eval₂ (w230459 := 1) hΦ h1 w081924 hmul (g l) (fun l' j hj J => ?_)
        (fun a _ j hj J => ?_)
    · rw [w995281 l' (Nat.lt_succ_of_le hj)]
      erw [MvPolynomial.coeff_X']
      split_ifs with w513829
      · subst w513829
        have w379370 : (0 : ℤ) ≤ Finsupp.weight ω (Finsupp.single ⟨(l', j), Nat.lt_succ_of_le hj⟩ 1) -
            (p : ℤ) ^ j * (1 - 2 * j) := by
          erw [v010248]
          simp only [ω]
          have := pow_nonneg (Int.natCast_nonneg p) j
          push_cast
          nlinarith
        exact hpos h0 (mul_nonneg hD0 (by exact_mod_cast w379370)) w379370
      · exact zero_mem _
    · rw [WittVector.map_coeff, coeff_C]
      split_ifs with w513829
      · subst w513829
        have e1 : (((Finsupp.weight ω (0 : v174850 fun _ : σ ⊕ ν => m + 1) - (p : ℤ) ^ j *
            (0 - (a.degree : ℤ) * 1 - 2 * j) : ℤ)) : ℝ) =
            (p : ℝ) ^ j * (a.degree + 2 * j) := by
          rw [map_zero]
          push_cast
          ring
        have hpj := pow_nonneg hp.le j
        refine hpos (hgs l a j (by omega)) ?_ ?_
        · rw [e1]
          calc ((d * a.degree : ℕ) : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)
              = D * ((p : ℝ) ^ j * a.degree) := by
                rw [hD]
                push_cast
                field_simp
                ring
            _ ≤ D * ((p : ℝ) ^ j * (a.degree + 2 * j)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpj) hD0
        · have : (0 : ℝ) ≤ (p : ℝ) ^ j * (a.degree + 2 * j) := by positivity
          rw [← e1] at this
          exact_mod_cast this
      · exact zero_mem _
  have hmem := hsub (σ ⊕ ν) (fun _ => (0 : ℤ)) _ w500537 I' I
  have w379370 : Finsupp.weight ω I -
      Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
      ((Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
    have e1 : Finsupp.weight ω I =
        ((Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
      rw [w891024]
    have e2 : Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((0 : ℤ) - 2 * v.1.2)) I' =
        -2 * ((Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) :
            ℤ) := by
      rw [w891024, ← w903802]
      congr 2
      funext v
      push_cast
      ring
    rw [e1, e2]
    push_cast
    ring
  rw [w379370] at hmem
  dsimp only [Φ] at hmem
  rw [if_neg (not_lt.2 (Int.natCast_nonneg _)), Int.cast_natCast] at hmem
  exact hmem

end Core

end w650876

open w650876 in
theorem w369375 : w650876 := by
  intro w951566 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w 𝔅 I hΓ hk _ _ w003287 w285542 hI
  have hg0 : ∀ l, (g l).coeff 0 = 0 := fun l => (w003287 l).1
  have hgs : ∀ l a, w130144 p K (m + 1) w (((c + k + 2) ^ 4 * a.degree : ℕ)) ((g l).coeff a) :=
    fun l a => (w003287 l).2.1 a
  obtain ⟨hmono, -⟩ := w951566 p K (m + 1) η S w
  rw [w239910, w864645 (K := K)]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h : index p m Γ I' ≤ index p m Γ I
  · refine Submodule.mul_mem_mul (w285542 I' (lt_of_le_of_lt h hI))
        (hmono ?_ (w436785 w951566 hSub w g hgs I I'))
    have hW := w068403 (p := p) hΓ I
    have hW' := w068403 (p := p) hΓ I'
    have w378092 := w817618 (p := p) I'
    have w290392 : m * index p m Γ I ≤ m * (θ * p ^ m) := Nat.mul_le_mul_left m hI.le
    have w964511 : m * index p m Γ I' ≤ m * index p m Γ I := Nat.mul_le_mul_left m h
    have hA : Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
        2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
        (m + 1) * (θ * p ^ m) := by
      have w667311 : 2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' ≤
          m * index p m Γ I' := by
        calc _ ≤ 2 * (m * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I') :=
              Nat.mul_le_mul_left 2 w378092
          _ = m * (2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2)
              I') := by ring
          _ ≤ m * index p m Γ I' := Nat.mul_le_mul_left m hW'
      have w427001 := hI.le
      nlinarith
    have w578897 : m + 1 ≤ k := by omega
    have hθ : θ ≤ k := by omega
    have hN : (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 6 := by
      have : (m + 1) * θ ≤ (c + k + 2) ^ 2 := by
        calc (m + 1) * θ ≤ k * k := Nat.mul_le_mul w578897 hθ
          _ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ = (c + k + 2) ^ 2 := by ring
      calc (c + k + 2) ^ 4 * ((m + 1) * θ) ≤ (c + k + 2) ^ 4 * (c + k + 2) ^ 2 :=
            Nat.mul_le_mul_left _ this
        _ = (c + k + 2) ^ 6 := by ring
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m *
          ((Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I +
          2 * Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => v.1.2 * p ^ v.1.2) I' : ℕ) : ℝ)
        ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) / p ^ m * (((m + 1) * (θ * p ^ m) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by positivity)
      _ = (((c + k + 2) ^ 4 * ((m + 1) * θ) : ℕ) : ℝ) := by
          push_cast
          field_simp
      _ ≤ (((c + k + 2) ^ 6 : ℕ) : ℝ) := by exact_mod_cast hN
  · rw [w343409 hSub hΓ g hg0 I I' (not_le.mp h), mul_zero]
    exact zero_mem _

end w439130.w078010
