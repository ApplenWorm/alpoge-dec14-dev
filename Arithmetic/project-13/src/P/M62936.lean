import P.M25012
import Q.M54411
import Q.M15210

section

noncomputable section
open scoped ENNReal

namespace w439130.w966260.v052606.w364115

variable (p : ℕ) [Fact p.Prime]

open Classical in
def w239441 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (w944057 p) b else 0

theorem w668760 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    w234217 p x A = ∑' b, w239441 p x A b := rfl

theorem w336237 {s m : ℕ} (v : Fin s × Fin m) : w944057 p v ≠ 0 := by
  simp [w944057, (Fact.out : p.Prime).ne_zero]

theorem w453686 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (w336237 p v) b).trans hb

theorem w806169 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * v655071 {b | Finsupp.weight (w944057 p) b ≤ w ∧ A b} =
        w234217 p x A * (1 - x)⁻¹ := by
  simp only [v655071, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, w668760, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [w239441, if_pos hA, ← w079300]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (w944057 p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [w239441, Set.indicator_apply, hA]

end w439130.w966260.v052606.w364115

end

end

section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w799217 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : w548559.w582300.Z m w) :
    w548559.w582300.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def w656681 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | w548559.w582300.Z n w}
  add_mem' hx hy := (w548559.v463352.w394201 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def w401175 [CharP S p] : w548559.w560912 (WittVector p S) where
  F x := w656681 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := w799217 (by omega) (w548559.w582300.Z.mul ha hb)

theorem w595635 [CharP S p] : Monotone (w401175 p S).F :=
  fun _ _ hxy _ hw => w799217 (by omega) hw

theorem w919672 {n : ℕ} (x y : WittVector p S) (hy : w548559.w582300.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : w548559.w582300.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [w996693, if_neg (not_not.2 hl)]
  have hs := w548559.v463352.w394201 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [w996693, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, w996693, w996693, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem w931586 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, w548559.w582300.Z n (f i)) :
    w548559.w582300.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := w548559.v463352.w394201 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem w200604 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : w548559.w582300.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem w045571 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => w548559.v463352.v159054 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => w548559.v463352.v159054 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact w548559.v463352.w189529 j (a i)
  exact w548559.w763967.1 h 0 (Nat.zero_le j)

theorem w539793 (a : WittVector p S) (j : ℕ) :
    w548559.w582300.Z (j + 1) (a - w548559.v463352.v159054 j a) ∧ (a - w548559.v463352.v159054 j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have w592256 : w548559.v463352.v159054 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [w996693]
    simp [w548559.v463352.v159054]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - w548559.v463352.v159054 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [w592256]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [w996693, if_neg (by omega)]
  · rw [w996693, if_pos (by omega)]

end w439130.w966260.v052606

open MvPolynomial w439130.w966260.v052606 in
theorem w439130.w966260.v052606.w457012 : ∀ (p : ℕ) [Fact p.Prime],
    w439130.w966260.v052606.w914589 p := by
  intro p _
  unfold w439130.w966260.v052606.w914589 w439130.w966260.v052606.w568536
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => w548559.v463352.v159054 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have w512847 : ∀ i, w548559.w582300.Z (j + 1) (h i) := fun i => (w539793 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (w401175 p S) 0
      (j + 1) P.totalDegree t h P w595635
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      w799217 (by simp) (w512847 i)⟩) le_rfl).2
  have w321072 : t + h = a := by funext i; simp [hh]
  rw [w321072] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have w751257 : w548559.w582300.Z (j + 2) R := w799217 (by simp; omega) hT'
  have w220495 : ∀ i ∈ (Finset.univ : Finset σ), w548559.w582300.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => w799217 (by simp) (w548559.w582300.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (w512847 i))
  have hsum := w931586 Finset.univ _ (j + 1) w220495
  have hY := w548559.v463352.w394201 hsum.1 (w799217 (by omega) w751257)
  have w188036 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [w188036, w919672 _ _ hY.1, hY.2, hsum.2, w751257 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w200604 _ _ (w512847 i), ht, w045571, (w539793 (a i) j).2]

end

end

section

noncomputable section

namespace w439130.w966260.v052606

open MvPolynomial w548559

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def w566294 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem w147831 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    w566294 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def w204688 (c : Λ →+* W) (Ψ : w560912 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    w566294 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : w560912 W} {κ δ : ℕ} {a h : σ → W}

theorem w204688.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : w204688 c Ψ κ δ a h d P)
    (hQ : w204688 c Ψ κ δ a h d Q) : w204688 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem w204688.v665726 (d : ℕ) : w204688 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem w204688.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : w204688 c Ψ κ δ a h d P) : w204688 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem w348314 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    w204688 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [w147831]

theorem w204688.v626329 (hΨ : Monotone Ψ.F) (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) :
    w204688 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (w659569 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (w659569 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have w035530 : w566294 c a h (X i * Q) =
        (a i + h i) * w566294 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [w147831, w147831, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [w035530]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem w204688.v957142 (hΨ : Monotone Ψ.F)
    (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    w204688 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.v626329 hΨ w659569 i

theorem w997779 (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    w204688 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact w348314 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.v957142 hΨ w659569 x b

theorem w741302 : w738273 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc w659569 hg
  have hP : w204688 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (w204688 c Ψ κ δ a h g) (fun _ _ => w204688.add)
      (w204688.v665726 g) fun m hm => ?_
    exact (w997779 hΨ hc w659569 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [w147831] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end w439130.w966260.v052606

end

end

section

noncomputable section
namespace w439130.w966260.v052606
open scoped ENNReal

theorem w101844 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    w234217 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ w944057 p v)⁻¹ := by
  rw [← w548559.w109562]
  unfold w234217
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem w673519 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    w234217 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      w234217 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [w101844]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : w944057 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def w827340 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem w163317 {N : ℕ} (hN : N ≠ 0) : w827340 N ^ N = 2⁻¹ := by
  unfold w827340
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem w082825 (N : ℕ) : 0 < w827340 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem w720434 {N : ℕ} (hN : N ≠ 0) : w827340 N < 1 := by
  by_contra h
  have h1 : 1 ≤ w827340 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [w163317 hN] at h1
  exact absurd h1 (by norm_num)

end w439130.w966260.v052606

theorem w439130.w966260.v052606.w242523 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w647782 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := w439130.w966260.v052606.w720434 hN
  exact ⟨_, w439130.w966260.v052606.w082825 _, hx, w439130.w966260.v052606.w163317 hN,
    w439130.w966260.v052606.w673519 p hx⟩

end

end
