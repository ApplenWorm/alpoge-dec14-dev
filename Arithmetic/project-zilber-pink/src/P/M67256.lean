module
public import Mathlib

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

structure w889322 (K A W : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G : (W → Prop) → Submodule K A
  mono : ∀ {S S' : W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one : ∀ {S : W → Prop}, S 0 → 1 ∈ G S
  mul : ∀ {S S' S'' : W → Prop}, (∀ w w', S w → S' w' → S'' (w + w')) → ∀ {x y : A},
    x ∈ G S → y ∈ G S' → x * y ∈ G S''

variable {K A W : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]

structure w038336 {M W : Type} [AddCommMonoid M] [AddCommMonoid W] (R : M → W → Prop) : Prop where
  zero : R 0 0
  add : ∀ a b w w', R a w → R b w' → R (a + b) (w + w')

theorem w691656 : w038336 fun a w : W => w = a := ⟨rfl, by rintro _ _ _ _ rfl rfl; rfl⟩

namespace w889322
variable (F : w889322 K A W) {M : Type} [AddCommMonoid M] {R : M → W → Prop}

def v663963 {W' : Type} [AddCommMonoid W'] (φ : W' →+ W) : w889322 K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, h s hs, rfl⟩)
  one h := F.one ⟨0, h, by simp⟩
  mul h _ _ := F.mul (by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, h s t hs ht, (map_add φ s t).symm⟩)

theorem v459462 (hR : w038336 R) {α : Type} (s : Finset α) {a : α → M} {x : α → A}
    (h : ∀ i ∈ s, x i ∈ F.G (R (a i))) : ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using F.one hR.zero
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h
    rw [Finset.prod_cons, Finset.sum_cons]
    exact F.mul (hR.add _ _) h.1 (ih h.2)

theorem v027533 (hR : w038336 R) {a : M} {x : A} (h : x ∈ F.G (R a)) (n : ℕ) :
    x ^ n ∈ F.G (R (n • a)) := by
  induction n with
  | zero => simpa using F.one hR.zero
  | succ n ih => rw [pow_succ, succ_nsmul]; exact F.mul (hR.add _ _) ih h

theorem w510676 {S : W → Prop} {x : A} (h : x ∈ F.G S) (z : ℕ) : (z : A) * x ∈ F.G S :=
  nsmul_eq_mul z x ▸ nsmul_mem h z

theorem w143685 {α : Type} (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  Finset.prod_induction x _ (fun _ _ => F.mul fun _ _ _ _ => trivial) (F.one trivial) h

theorem w901464 {x : A} (h : x ∈ F.G fun _ => True) (n : ℕ) : x ^ n ∈ F.G fun _ => True := by
  simpa using F.w143685 (Finset.range n) fun _ _ => h

theorem w035970 {S : W → Prop} (hS : ∀ w w', S w → S (w + w')) {α : Type}
    (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i - 1 ∈ F.G S) : ∏ i ∈ s, x i - 1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y - 1 ∈ F.G S) (fun y z hy hz => ?_) (by simp) h
  rw [show y * z - 1 = (y - 1) * (z - 1) + ((y - 1) + (z - 1)) by ring]
  exact add_mem (F.mul (fun w _ hw _ => hS _ _ hw) hy hz) (add_mem hy hz)

theorem w049549 {R' : M → W → Prop} (hR : w038336 R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {α : Type} (s : Finset α) {a : α → M}
    {x y : α → A} (hy : ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy : ∀ i ∈ s, x i - y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  have hx : ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hy hxy hx
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, show x i * ∏ j ∈ s, x j - y i *
      ∏ j ∈ s, y j = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) by ring]
    refine add_mem (F.mul (hR' _ _) hxy.1 (F.v459462 hR s hx.2)) (F.mul (fun w w' hw hw' => ?_)
      hy.1 (ih hy.2 hxy.2 hx.2))
    rw [add_comm (a i), add_comm w]
    exact hR' _ _ _ _ hw' hw

theorem w244032 {R' : M → W → Prop} (hR : w038336 R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {a : M} {x y : A} (hy : y ∈ F.G (R a))
    (hxy : x - y ∈ F.G (R' a)) (n : ℕ) : x ^ n - y ^ n ∈ F.G (R' (n • a)) := by
  have hx : x ∈ F.G (R a) := by simpa using add_mem (F.mono (hle _) hxy) hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul,
      show x ^ n * x - y ^ n * y = (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine add_mem (F.mul (hR' _ _) ih hx) (F.mul (fun w w' hw hw' => ?_) (F.v027533 hR hy n) hxy)
    rw [add_comm (n • a), add_comm w]
    exact hR' _ _ _ _ hw' hw

variable {σ : Type} {P P' : (σ →₀ ℕ) → W → Prop}

def v897839 (P : (σ →₀ ℕ) → W → Prop) (Q : MvPolynomial σ A) : Prop := ∀ I, Q.coeff I ∈ F.G (P I)

variable {F}

theorem v897839.mul (hP : w038336 P) {Q Q' : MvPolynomial σ A} (h : F.v897839 P Q)
    (h' : F.v897839 P Q') : F.v897839 P (Q * Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)

theorem w601455 (hP : w038336 P) : F.v897839 P 1 := fun I => by
  classical
  by_cases hI : I = 0
  · subst hI; simpa using F.one hP.zero
  · simp [coeff_one, Ne.symm hI]

theorem v897839.v227210 (hP : w038336 P) {α : Type} (s : Finset α) {Q : α → MvPolynomial σ A}
    (h : ∀ i ∈ s, F.v897839 P (Q i)) : F.v897839 P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.v897839 P) (fun _ _ => v897839.mul hP) (w601455 hP) h

theorem v897839.w098789
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w'))
    {Q Q' : MvPolynomial σ A} (h : F.v897839 P Q) (h' : F.v897839 P Q') (h0 : constantCoeff Q = 1)
    (w918091 : constantCoeff Q' = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (Q * Q').coeff I - (Q.coeff I + Q'.coeff I) ∈ F.G (P' I) := by
  classical
  rw [constantCoeff_eq] at h0 w918091
  have h1 : ((I, 0) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal I := by simp
  have h2 : ((0, I) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈
      (Finset.HasAntidiagonal.antidiagonal I).erase (I, 0) := by simp [hI, Ne.symm hI]
  rw [coeff_mul, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  simp only [h0, w918091, mul_one, one_mul]
  rw [← add_assoc, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun q hq => ?_
  simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hq
  obtain ⟨w190203, w403134, hq⟩ := hq
  have a1 : q.1 ≠ 0 := fun e => w190203 (Prod.ext e (by simpa [e] using hq))
  have a2 : q.2 ≠ 0 := fun e => w403134 (Prod.ext (by simpa [e] using hq) e)
  rw [← hq]
  exact F.mul (fun w w' => hP' _ _ w w' a1 a2) (h _) (h' _)

theorem v897839.w259142 (hP : w038336 P)
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w')) {α : Type}
    (s : Finset α) {Q : α → MvPolynomial σ A} (h : ∀ i ∈ s, F.v897839 P (Q i))
    (h0 : ∀ i ∈ s, constantCoeff (Q i) = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [coeff_one, Ne.symm hI]
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h h0
    rw [Finset.prod_cons, Finset.sum_cons]
    have hc : constantCoeff (∏ j ∈ s, Q j) = 1 := by rw [map_prod]; exact Finset.prod_eq_one h0.2
    convert add_mem (v897839.w098789 hP' h.1 (v897839.v227210 hP s h.2) h0.1 hc hI) (ih h.2 h0.2)
      using 1
    ring

end w889322

end w357961.w560388.w846893.w458571
