import P.M62238

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w932820

private def w715385 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  w714333 p K (m + 1) w ((n : ℝ) / p ^ m)

private def w272743 (p m D : ℕ) {κ : Type} (v : v973332 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem w991509 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (w715385 p m K w) ∧ (1 : S) ∈ w715385 p m K w 0 ∧
      ∀ a b, w715385 p m K w a * w715385 p m K w b ≤ w715385 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := w862524 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [w715385] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [w715385, Int.cast_add] at this ⊢
    rwa [add_div]

private def v897839 (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    w715385 p m K w (Finsupp.weight (w272743 p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem v897839.mono (w862524 : v748001.w800262) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v897839 p m D K w γ a) :
    v897839 p m D K w γ' a := by
  intro j hj I
  refine (w991509 w862524 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem w458345 (γ : ℤ) :
    v897839 p m D K w γ (0 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem w601455 (w862524 : v748001.w800262) :
    v897839 p m D K w 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [w715385] using (w862524 p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem w054283 (w862524 : v748001.w800262) {e : ℕ} {s : WittVector p S}
    (hs : w130144 p K (m + 1) w (e : ℝ) s) :
    v897839 p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((w862524 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ w527694.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem w674806 (w862524 : v748001.w800262) (a : κ) :
    v897839 p m D K w (D : ℤ) (w317477 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [w317477, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : v973332 fun _ : κ => m + 1,
        Finsupp.weight (w272743 p m D) (Finsupp.single v 1) = w272743 p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [w272743, sub_self]
    simpa [w715385] using (w862524 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section w289150
variable (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include w862524 hSub

private theorem w338879 :
    (∀ γ (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 p m D K w γ a →
      v897839 p m D K w γ b → v897839 p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 p m D K w γ a →
      v897839 p m D K w γ' b → v897839 p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := w991509 (p := p) (m := m) (K := K) w862524 w
  obtain ⟨w081924, w728137, -⟩ := hSub p m K S κ (w715385 p m K w) (w272743 p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (w081924 γ a b ha hb).1, w728137⟩

private theorem w965937 {α : Type} (γ : ℤ) (f : α → WittVector p (v129527 S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, v897839 p m D K w γ (f i)) :
    v897839 p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w458345 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w338879 w862524 hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem w339449 (a : κ) (n : ℕ) :
    v897839 p m D K w ((D : ℤ) * n) (w317477 p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using w601455 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) w862524
  | succ n ih =>
    rw [pow_succ]
    refine v897839.mono w862524 (le_of_eq ?_)
      ((w338879 w862524 hSub).2 _ _ _ _ ih (w674806 (D := D) (K := K) (w := w) w862524 a))
    push_cast
    ring

private theorem w666645 (e : κ →₀ ℕ) (s : Finset κ) :
    v897839 p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, w317477 p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w601455 (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) w862524
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine v897839.mono w862524 (le_of_eq ?_)
      ((w338879 w862524 hSub).2 _ _ _ _ (w339449 w862524 hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem w659210 [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, w130144 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    v897839 p m D K w 0 (eval₂Hom (WittVector.map C) (w317477 p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine w965937 w862524 hSub _ _ _ fun a _ => ?_
  refine v897839.mono w862524 (le_of_eq ?_)
    ((w338879 w862524 hSub).2 _ _ _ _ (w054283 w862524 (hf a))
      (w666645 w862524 hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end w289150

private theorem w292553 (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : w300491 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, w130144 p K (m + 1) w c (x l))
    (hg : ∀ l a, w130144 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    v897839 p m D K w (-(c : ℤ)) (w059907 p m x g l) := by
  have h := (w338879 w862524 hSub).1 _ _ _ (w054283 (D := D) w862524 (hx l))
    (v897839.mono w862524 (by omega) (w659210 w862524 hSub (g l) (hg l)))
  exact h

private theorem w259113 {p m D : ℕ} {κ : Type} (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (w272743 p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, w272743]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem w829400 {p m : ℕ} {ι : Type} (c : ℕ) (I : v174850 fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem w459997 {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : v174850 fun _ : ι => m + 1) (h : v957260 p 1 I ≤ k) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      v957260 p 1 I * p ^ m := by
    simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h w527694.le
  exact_mod_cast this

private theorem w173614 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem w301238 {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end w932820

open w932820 in
theorem w207599 : w932820 := by
  intro w862524 hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := w991509 (p := p) (m := m) (K := K) w862524 w
  obtain ⟨-, -, w295639⟩ := hSub p m K S (σ ⊕ ν) (w715385 p m K w)
    (w272743 p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have w167635 := fun l => w292553 w862524 hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := w295639 (σ ⊕ ν) (fun _ => -(c : ℤ)) _ w167635
  have w694585 : Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (w173614 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have w157360 : Finsupp.weight (w272743 p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (w259113 I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast w694585) (by positivity))
  have w815056 : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (w301238 w815056)
  have hfin : w715385 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      w714333 p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [w715385]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have w523335 := w459997 (p := p) (m := m) (k := k) I' (hB hI')
  have hn := w829400 (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left w523335 hA
  push_cast at hbound w157360 hB' hn ⊢
  nlinarith

end w439130.w078010
