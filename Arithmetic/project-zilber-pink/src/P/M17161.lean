import Mathlib

set_option autoImplicit false

noncomputable section
namespace w228282.w240050
open Matrix Complex Module

def w391106 {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem w532794 (A B : Matrix m n ℂ) : w391106 (A + B) = w391106 A + w391106 B := by ext; simp [w391106]
theorem w464336 (A B : Matrix m n ℂ) : w391106 (A - B) = w391106 A - w391106 B := by ext; simp [w391106]
theorem w801728 : w391106 (0 : Matrix m n ℂ) = 0 := by ext; simp [w391106]
theorem w554814 (A : Matrix m n ℂ) : w391106 (w391106 A) = A := by ext; simp [w391106]
theorem w545258 (t : ℂ) (A : Matrix m n ℂ) : w391106 (t • A) = (starRingEnd ℂ t) • w391106 A := by ext; simp [w391106]
theorem w647911 (t : ℝ) (A : Matrix m n ℂ) : w391106 ((t * I) • A) = -(t * I) • w391106 A := by ext; simp [w391106]
theorem w283938 [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : w391106 (A * B) = w391106 A * w391106 B := Matrix.map_mul

def w199037 (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | w391106 A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, w532794]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, w801728]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, w545258]; exact K.smul_mem _ a

theorem w822453 (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (w199037 K) = finrank ℂ K := by
  let e : w199037 K ≃+ K :=
    { toFun := fun A => ⟨w391106 A.1, A.2⟩
      invFun := fun A => ⟨w391106 A.1, show w391106 (w391106 A.1) ∈ K by rw [w554814]; exact A.2⟩
      left_inv := fun A => Subtype.ext (w554814 _)
      right_inv := fun A => Subtype.ext (w554814 _)
      map_add' := fun A B => Subtype.ext (w532794 _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (w545258 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem v620455 {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem w568904 {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [v620455]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem v193183 {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem w773760 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure v479324 (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  w601501 : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, w601501 p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  w059037 : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', w601501 b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, w391106 (el (c, a, b, S)) = el (starRingEnd ℂ c, w391106 a, w391106 b, w391106 S)
  w477689 : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, w391106 A ∈ h

namespace v479324
variable (X : v479324 n m r)

structure w806778 (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  w658416 : j * j = -1
  re : w391106 j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def v436134 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def v575289 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def w966260 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def v461021 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def v191352 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.v436134 J ⊔ X.w966260 ⊔ w199037 (X.v575289 J)
def v011509 (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.v436134 J ⊓ X.w966260 ⊔ X.v461021 ⊔ w199037 (X.v436134 J ⊓ X.w966260)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem w530945 {A : Matrix n n ℂ} : A ∈ X.v436134 J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem w492812 {A : Matrix n n ℂ} : A ∈ X.v575289 J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem w795931 {A : Matrix n n ℂ} : A ∈ X.w966260 ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem w275030 {A : Matrix n n ℂ} : A ∈ X.v461021 ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem w806778.D (P : X.w806778 J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.w059037 _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem w806778.v634011 (P : X.w806778 J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.w601501 x b - (2 * I) • S) := by
  rw [P.eq, X.w059037 _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem w806778.w403562 (P : X.w806778 J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.w658416, Matrix.neg_mul, Matrix.one_mul]

theorem w806778.w061318 (P : X.w806778 J j x y) (a : Matrix m m ℂ) : w391106 (ad j a) = ad j (w391106 a) := by
  rw [v620455, w464336, w283938, w283938, P.re, v620455]

theorem w806778.v918797 (P : X.w806778 J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.v436134 J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (w530945.1 h).2
  obtain ⟨w747348, S1, e1⟩ := P.D c ha b S
  obtain ⟨w583709, w649985, e2⟩ := P.D 0 (X.w477689 _ P.sp _ ha) w747348 S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem w806778.v527400 (P : X.w806778 J j x y) {A : Matrix n n ℂ} (h : A ∈ w199037 (X.v575289 J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := w492812.1 h
  refine ⟨w554814 A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨w747348, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨w456038, w475049, w303567⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : w391106 A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (v193183 i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, w456038, w475049, w303567, ← map_smul]
    simp
  refine ⟨w391106 a, w391106 b, w391106 S, by rw [← w554814 A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.w061318, w456038]
    simpa using w647911 2 a
  · have a1 : a = 0 := by rw [← w554814 a, a0, w801728]
    rw [e2, a1, P.v634011, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, w079641⟩ := X.inj _ _ _ _ h2
    have w850354 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have w277002 : b = 0 := by
      have := P.w403562 b
      rw [w850354, Matrix.mul_smul, w850354] at this
      exact v193183 (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have w585468 : X.w601501 x b - (2 * I) • S - (2 * I) • S = 0 := w079641
    rw [w277002, map_zero] at w585468
    have S0 : S = 0 := v193183 (t := 4 * I) (by simp) (by linear_combination (norm := module) -w585468)
    rw [← w554814 A, e2, a1, w277002, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, w801728]

theorem w806778.v556037 (P : X.w806778 J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.w601501 x b = (2 * I) • S := by
  rw [P.v634011, P.v634011, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, w079641⟩ := X.inj _ _ _ _ h
  have w850354 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have w585468 : X.w601501 x (j * b - I • b) - (2 * I) • (X.w601501 x b - (2 * I) • S) -
    (2 * I) • (X.w601501 x b - (2 * I) • S) = 0 := w079641
  rw [Matrix.mul_sub, Matrix.mul_smul, P.w403562] at w850354
  have k : j * b - I • b = 0 :=
    v193183 (t := 4 * I) (by simp) (by linear_combination (norm := module) -w850354 - I_mul_I • b)
  rw [k, map_zero] at w585468
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (v193183 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -w585468))⟩

theorem v407508 {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact v193183 (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem w806778.v989340 (P : X.w806778 J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.v436134 J ⊔ X.w966260) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.v436134 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, w747348, S1, rfl⟩ := w795931.1 hq
  have e1 : p = X.el (c, a, b - w747348, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, w583709, w649985, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.v918797 ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem w806778.w373575 (P : X.w806778 J j x y) : X.v191352 J ≤ X.h ∧ finrank ℂ (X.v191352 J) + finrank ℂ ↥(X.v436134 J ⊓ X.w966260) =
    finrank ℂ (X.v436134 J) + finrank ℂ X.w966260 + finrank ℂ (X.v575289 J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.v527400 h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.v436134 J) X.w966260
  have h2 := w773760 (X.v436134 J ⊔ X.w966260) (w199037 (X.v575289 J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, w456038, w475049⟩ := P.v527400 b
    exact w475049 (v407508 (P.v989340 a).1 w456038))
  rw [w822453] at h2
  unfold v191352
  omega

theorem w806778.w136503 (P : X.w806778 J j x y) : X.v011509 J ≤ X.w966260 ∧ finrank ℂ (X.v011509 J) =
    2 * finrank ℂ ↥(X.v436134 J ⊓ X.w966260) + finrank ℂ X.v461021 := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.v436134 J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.v556037 h.2).2
    rw [map_zero] at this
    rw [v193183 (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => w795931.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := w795931.1 h.2
    exact w795931.2 ⟨w554814 A ▸ X.hc _ a, w391106 b, w391106 S, by rw [← w554814 A, ← e, X.conj, map_zero, w801728]⟩
  have h1 := w773760 (X.v436134 J ⊓ X.w966260) X.v461021 (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := w773760 (X.v436134 J ⊓ X.w966260 ⊔ X.v461021) (w199037 (X.v436134 J ⊓ X.w966260)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, w747348, S1, rfl⟩ := w795931.1 hp.2
    obtain ⟨-, w649985, rfl⟩ := w275030.1 hq
    have b' : w391106 (X.el (0, 0, w747348, S1) + X.el (0, 0, 0, w649985)) ∈ X.v436134 J := b.1
    have e : w391106 (X.el (0, 0, w747348, S1) + X.el (0, 0, 0, w649985)) = X.el (0, 0, w391106 w747348, w391106 (S1 + w649985)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, w801728]
    rw [e] at b'
    have w456038 := congrArg w391106 (P.v556037 hp.1.2).1
    rw [w283938, P.re, w545258, conj_I, (P.v556037 b'.2).1] at w456038
    have w475049 : w391106 w747348 = 0 := v193183 (t := 2 * I) (by simp) (by linear_combination (norm := module) w456038)
    rw [w475049] at b' e
    rw [← w554814 (_ + _), e, z _ b', w801728])
  rw [w822453] at h2
  unfold v011509
  omega

theorem w806778.v034729 (P : X.w806778 J j x y) (w513829 : J ∈ X.h) : X.h ≤ X.v191352 J ∧ X.w966260 ≤ X.v011509 J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ w513829 _ (X.hb _ w513829 _ h)) (X.h.smul_mem _ (X.hb _ w513829 _ h)))
  have w450000 : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.v436134 J := fun A h =>
    w530945.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, w568904 P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have w456038 : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.v575289 J := fun A h =>
    w492812.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, w568904 P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨w747348, S1, e1⟩ := P.D c ha b S
    obtain ⟨w583709, w649985, e2⟩ := P.D 0 (X.w477689 _ P.sp _ ha) w747348 S1
    refine ⟨(8 : ℂ)⁻¹ • (w583709 - t • w747348), (8 : ℂ)⁻¹ • (w649985 - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have w669737 : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.v634011, P.v634011, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.w403562]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have w694113 : w391106 a' = a := by
      have := congrArg w391106 e'
      rw [w554814, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨w747348, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨w583709, w649985, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := w450000 A h
    have w066881 := w456038 _ (X.hc A h)
    have w894543 := hm (2 * I) A h
    rw [e1] at m1 w894543
    rw [e2] at w066881
    have w258653 : w391106 _ ∈ w199037 (X.v575289 J) := show w391106 (w391106 _) ∈ X.v575289 J by rw [w554814]; exact w066881
    have w743280 := sub_mem (X.hc _ w066881.1) w894543
    have w399601 := w795931.2 ⟨w743280, w391106 w583709 - w747348, w391106 w649985 - S1, by
      rw [X.conj, ← map_sub, w545258, w464336, w545258, P.w061318, P.w061318, w694113]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := w199037 (X.v575289 J)) (Submodule.add_mem_sup m1 w399601))
      (Submodule.mem_sup_right w258653)
    unfold v191352
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := w795931.1 h
    have w219224 : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.v436134 J ⊓ X.w966260 := by
      intro b S a
      obtain ⟨S', e⟩ := w669737 b S
      have m1 := hm (2 * I) _ a
      have w066881 := w450000 _ a
      rw [e] at m1 w066881
      exact ⟨S', m1, w066881, add_mem (w795931.2 ⟨a, _, _, rfl⟩) (w795931.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, w066881⟩ := w219224 b S a
    have w894543 := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, w801728] at e0
    obtain ⟨w649985, w258653, w743280⟩ := w219224 _ _ (e0 ▸ w894543)
    have e1 : j * w391106 (-(2⁻¹ * I) • (j * b - I • b)) - I • w391106 (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [w545258, w464336, w283938, P.re, w545258, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.w403562]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • w391106 b)
    rw [e1, smul_zero] at w258653 w743280
    rw [← e0] at w743280
    have w399601 : w391106 _ ∈ w199037 (X.v436134 J ⊓ X.w966260) := show w391106 (w391106 _) ∈ X.v436134 J ⊓ X.w966260 by rw [w554814]; exact w743280
    have w605206 : w391106 (X.el (0, 0, 0, w649985)) ∈ X.v461021 :=
      w275030.2 ⟨X.hc _ w258653, w391106 w649985, by rw [X.conj, map_zero, w801728, w801728]⟩
    have := sub_mem (Submodule.mem_sup_left (T := w199037 (X.v436134 J ⊓ X.w966260)) (Submodule.add_mem_sup w066881 w605206))
      (Submodule.mem_sup_right w399601)
    rw [w532794, w554814] at this
    unfold v011509
    convert this using 1
    abel

theorem w806778.split (P : X.w806778 J j x y) (hf : X.h ≤ X.v191352 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z w747348 S1 w583709 w649985, X.el (0, z, w747348, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, w583709, w649985) ∈ X.v436134 J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨w450000, z, w747348, S1, rfl, w456038, -⟩ := P.v527400 hq
  have e1 : p = X.el (c, a - z, b - w747348, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨w475049, w583709, w649985, w303567⟩ := P.v989340 (e1 ▸ hp)
  exact ⟨z, w747348, S1, w583709, w649985, w450000, w456038, w475049, w303567⟩

theorem w806778.norm (P : X.w806778 J j x y) (hf : X.h ≤ X.v191352 J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, w747348, S1, w583709, w649985, w450000, w456038, w475049, w303567⟩ := P.split hf h
  obtain ⟨z', w462446, w831177, -, -, w702372, l1, w079641, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ w303567.1)
  have w796452 := X.hc _ w702372
  have w850354 := congrArg w391106 l1
  have w585468 := congrArg w391106 w079641
  rw [X.conj, map_zero] at w796452
  simp only [w464336, w545258, P.w061318, w554814, w801728, map_neg, map_mul, conj_I, map_ofNat] at w850354 w585468
  simp only [map_sub, w850354, w456038, map_smul] at w475049 w585468
  have e : ad j a = (2 * I) • (w391106 z' - z) := sub_eq_zero.1 (v193183 (t := 4 * I) (by simp)
    (by linear_combination (norm := module) w585468 - w475049))
  refine ⟨(2 * I) • (w391106 w462446 - w747348), (2 * I) • (w391106 w831177 - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem w796452 w450000) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem w806778.v509008 (P : X.w806778 J j x y) (hf : X.h ≤ X.v191352 J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, w583709, w649985, -, w456038, w475049, w303567⟩ := P.split hf h
  have w403562 : ad j j = 0 := sub_self _
  have z0 : z = 0 := v407508 (by
    simp only [map_sub, w403562, map_zero] at w475049
    linear_combination (norm := module) -w475049) w456038
  rw [z0, sub_zero] at w303567
  obtain ⟨f, rfl⟩ : ∃ f, w583709 = x - f := ⟨x - w583709, by abel⟩
  have e : X.el (0, 0, f, y - w649985) = J - X.el (I, j, x - f, w649985) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.v556037 (b := f) (S := y - w649985) (by
    have w031389 : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, w031389, map_zero]
    linear_combination (norm := module) -(w530945.1 w303567).2)
  have x1 := congrArg w391106 P.ev
  have w207706 := congrArg w391106 f1
  simp only [w283938, P.re, w545258, map_neg, conj_I] at x1 w207706
  have u1 := X.hb _ w303567.1 _ (X.hb _ w303567.1 _ (X.hc _ w303567.1))
  rw [X.conj, P.re, X.w059037 _ _ _ _ _ _ _ _ P.sp P.sp, w403562, X.w059037 _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨w831177, w780697⟩ : ∃ w831177, X.el (0, 0, (4 : ℂ) • w391106 f, w831177) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [w464336, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, w207706, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • w391106 f⟩
  obtain ⟨w005260, w991243⟩ : ∃ w005260, X.el (0, 0, f, w005260) ∈ X.h := ⟨(4 : ℂ)⁻¹ • w391106 w831177, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ w780697) using 1
    rw [X.conj, ← map_smul]
    simp [w545258, w554814, w801728, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ w303567.1 _ w991243)
  rw [X.w059037 _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem w303567.1 w991243) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = w649985 + w005260 + -(2⁻¹ * I) • (X.w601501 (x - f) f + (2 * (0 : ℂ)) • w649985 - (2 * I) • w005260)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - w649985 - w005260)

theorem w806778.v387518 (P : X.w806778 J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.w806778 J' j' x' y') (w513829 : J' ∈ X.h) :
    finrank ℂ (X.v436134 J) + finrank ℂ (X.v575289 J) ≤ finrank ℂ (X.v436134 J') + finrank ℂ (X.v575289 J') ∧
    (finrank ℂ (X.v436134 J') + finrank ℂ (X.v575289 J') ≤ finrank ℂ (X.v436134 J) + finrank ℂ (X.v575289 J) → X.h ≤ X.v191352 J) := by
  have a1 := Submodule.finrank_mono P.w373575.1
  have a2 := Submodule.finrank_mono P.w136503.1
  have w747348 := Submodule.finrank_mono (P'.v034729 w513829).1
  have w583709 := Submodule.finrank_mono (P'.v034729 w513829).2
  have c1 := P.w373575.2
  have c2 := P.w136503.2
  have d1 := P'.w373575.2
  have d2 := P'.w136503.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.w373575.1 (by omega)).ge⟩

end v479324
end w228282.w240050
