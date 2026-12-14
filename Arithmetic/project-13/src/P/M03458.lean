import P.M72512
import P.M12801
import P.M23272

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w475466

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def w637677 (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem w256405 (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : w637677 Φ e q) : w637677 Φ e' q :=
  fun a => hmono h (hq a)

private theorem w713354 {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    w637677 Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem w286445 (hmono : Monotone Φ) (w313712 : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : w637677 Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) w313712
  · exact zero_mem _

private theorem w865074 {e : ℕ} {q r : MvPolynomial ι A} (hq : w637677 Φ e q)
    (hr : w637677 Φ e r) : w637677 Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem w995219 {e : ℕ} {q r : MvPolynomial ι A} (hq : w637677 Φ e q)
    (hr : w637677 Φ e r) : w637677 Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem w704889 {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, w637677 Φ e (f b)) : w637677 Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem w480428 (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : w637677 Φ e q) (hr : w637677 Φ e' r) :
    w637677 Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem w860748 (w313712 : (1 : A) ∈ Φ 0) : w637677 Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact w713354 w313712

private theorem w975573 (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : w637677 Φ e q) (n : ℕ) : w637677 Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using w860748 w313712
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w480428 hmul ih hq

private theorem w603627 (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, w637677 Φ (d b) (f b)) :
    w637677 Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860748 w313712
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact w480428 hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem w920104 (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w313712
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem w835024 (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := w920104 w313712 hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem w750674 (hmono : Monotone Φ) (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine w835024 w313712 hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) w313712
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem w180527 (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem w727975 (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, w180527, hf, coeff_mul_X']
    simp [mul_comm]

private theorem w571153 (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have w713276 : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, w713276]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact w180527 _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [w727975, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem w951128 {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (w313712 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (w795580 : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    w637677 Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, w637677 Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => w865074 (w713354 (hx l)) (w286445 hmono w313712 c l)
  rw [F.as_sum, map_sum]
  refine w704889 _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have w728137 := w603627 w313712 hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => w975573 w313712 hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (w795580 b hb)
  exact w256405 hmono (by omega) (w480428 hmul (w713354 (hF b)) w728137)

end Expansion

private theorem w796526 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (w714333 p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : w130144 p K n w c a) :
    w130144 p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def w837801 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (w714333 p K n w))
    (w579418 : w130144 p K n w 0 0)
    (w081924 : ∀ (c : ℕ) a b, w130144 p K n w c a → w130144 p K n w c b →
      w130144 p K n w c (a + b) ∧ w130144 p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | w130144 p K n w e a}
  add_mem' ha hb := (w081924 e _ _ ha hb).1
  zero_mem' := w796526 hmono (Nat.cast_nonneg e) w579418
  neg_mem' ha := (w081924 e _ _ ha ha).2

private theorem w160657 (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end w475466

open w475466 in
theorem w187037 : w475466 := by
  intro w477261 hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx w513829
  obtain ⟨w944641, w220859, -, -, hint, w031502, w679951, -⟩ := w477261 p K (m + 1) η S w
  have w579418 : w130144 p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := w837801 p K (m + 1) w w944641 w579418 w031502
  have hmono : Monotone Φ := fun a b hab y hy =>
    w796526 w944641 (by exact_mod_cast hab) hy
  have w313712 : (1 : WittVector p S) ∈ Φ 0 := by
    change w130144 p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => w679951 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change w130144 p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) w220859
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have w354342 : ∀ i, w637677 Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine w951128 x hmono w313712 hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have w107972 : ∀ i, w092630 p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [w727975, eval_map]
    rfl
  have h0 : ∀ l, (w149587 p ρ x l).coeff 0 = 0 ∧
      w637677 Φ (c * k) (w149587 p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, w286445 hmono w313712 _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [w149587, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [w107972 i, sub_self]
      · simp only [w149587, Sum.elim_inr]
        refine w995219 (w354342 i) (w713354 ?_)
        rw [w107972 i]
        exact w354342 i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (w149587 p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have w557112 : M.det = w092630 p K x (v882934 ρ) := by
    have w206190 : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, w149587, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, w149587, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have w209487 : M.toBlocks₂₂ =
        (w092630 p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, w149587, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have w713276 : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [w713276, ↓reduceIte, sub_zero]
      rw [w571153, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, w206190, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, w209487, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', w313134⟩ := w513829.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ w313134 (w750674 hmono w313712 hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have w332441 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, w557112, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (w149587 p ρ x) B hmono w313712 hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB w332441
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (w160657 c k)) ((hg l).2.1 a)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w275460

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w483777 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : v129527 S fun _ : κ => m + 1} (hP : P ∈ w051582 p m Γ T κ S) {I : v174850 fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem w271056 {Γ : ℕ} {κ : Type} {I J : v174850 fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem w566885 {κ : Type} [DecidableEq κ] {I J : v174850 fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : w731930 p I l ≤ w731930 p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold w731930; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem w427623 {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : v129527 S fun _ : κ => m + 1) (J : v174850 fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem w014241 {A S ι : Type} [CommRing A] [CommRing S]
    (c : A →+* WittVector p S)
    (x y : w300491 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem w038720 {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((w092630 p K (w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (w092630 p K x f).coeff j := by
  set φ := w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have w428092 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (v129527 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [w439130.w966260.v542217.w092630, coe_eval₂Hom]
  rw [eval₂_comp_left, w428092]
  refine w014241 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, w357961.w560388.w846893.w317477,
    WittVector.coeff_mk]
  split
  · rw [hφ, w357961.w560388.w846893.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem w044200 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : w007973 K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => w092630 p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact w038720 x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end w275460

open w275460 in
theorem w128648 : w438384 → w512360 →
    w932820 → w540152 → w275460 := by
  intro w497603 w668883 w883164 hJI w862524 hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ
      hQ w307406 hx hu hg
    hI w895881
  obtain ⟨E, hE, hmem⟩ := w307406
  set z := w059907 p m x g with hz
  set U := (w092630 p K z (v882934 ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI w862524 hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : w800910 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) *
    w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with w672165
  let W' : Submodule K (v129527 S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, w731930 p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by
        rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by
        rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have w539582 : ∀ P ∈ w051582 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [w483777 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, w455882, -⟩ := w862524 p K (m + 1) η S w
  have w610183 : w714333 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤
          w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => w455882 _ _ a b ha hb
  have w313712 : w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) ≤
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have w220495 : ∀ M ∈ w360719 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ w271546 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ w271546 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, w044200]
    set A := ev K _ (fun i => WittVector.map C (w092630 p K x (ρ i)) +
      w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := w497603 hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => w092630 p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => w092630 p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (w539582 _ (Ideal.mul_mem_right _ _ hH))
    intro J w513829 hJt
    have h1 := w427623 (m := m) A (V * ev K _ z B) J
      (w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)))
      (w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => w668883 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => w566885 hI' _) _) hJt))
      (fun I' hI' => w610183 (w427623 (m := m) V (ev K _ z B) I' _ _
        (fun I'' w948653 => hV I'' ((w271056 w948653).trans ((w271056 hI').trans w513829)))
        (fun I'' w948653 => w883164 w862524 hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((w271056 w948653).trans ((w271056 hI').trans w513829)))))
    exact h1
  have w264725 : ∀ P ∈ w717044 p K (m + 1) (t : ℝ) k
      (fun i => w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * w271546 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact w220495 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have w632629 : ev K _ z ((w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (v882934 ρ)).coeff 0) =
      (w092630 p K z (v882934 ρ)).coeff 0 := w038720 z _ (Nat.zero_le _)
  have hfin : V * U * w800910 p m x g Q ∈ W' := by
    have := w264725 _ hmem
    rwa [map_mul, map_pow, w632629, ← hU, ← hN, ← mul_assoc] at this
  have w220781 : (V * U - 1) * w800910 p m x g Q ∈ W' :=
    w539582 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin w220781
  rw [show V * U * w800910 p m x g Q - (V * U - 1) * w800910 p m x g Q =
    w800910 p m x g Q by ring] at this
  exact this I hI w895881

end w439130.w078010

end
