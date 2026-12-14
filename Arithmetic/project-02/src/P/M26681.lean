import P.M01546
import P.M32220
import P.M94283
import P.M44185
import P.M21179

noncomputable section

namespace w439130.w893729.w135607

open Module w902588

namespace v494048

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def v810589 (V : Submodule k F) (D : v211053 k F) : Prop :=
  V ≤ w169090 k D ∧ ∀ P : w877358 k F, ∃ s ∈ V, s ≠ 0 ∧ P.v121985 s + D P = 0

theorem w388649 (A : v211053 k F) (P : w877358 k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [w030724 k F]

theorem w590406 (A : v211053 k F) (P : w877358 k F) : v211053.v957260 (A - Finsupp.single P 1) = A.v957260 - 1 := by
  rw [v211053.w670036]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem w946431 {A B : v211053 k F} (h : A ≤ B) : A.v957260 ≤ B.v957260 := by
  have : 0 ≤ v211053.v957260 (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [v211053.w670036] at this
  omega

variable (cl : w325526)
include cl

theorem w073840 {A : v211053 k F} (h : w169090 k A ≠ ⊥) : 0 ≤ A.v957260 :=
  not_lt.mp fun h' => h (cl.w171880 k F A h')

theorem w840153 {A : v211053 k F} {P : w877358 k F} {s : F} (h : s ∈ w169090 k A) :
    s ∉ w169090 k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.v121985 s + A P = 0 := by
  classical
  rw [cl.w335429] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.w428718 s0).mp (h Q)
    rw [Q.w428718 s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.w428718 s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem w326135 {V : Submodule k F} (hV : V ≠ ⊥) {A : v211053 k F} (h : V ≤ w169090 k A) : ∃ D ≤ A, v810589 V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.v957260 < n := ⟨A.v957260.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (w073840 cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ w169090 k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [w590406]; omega)
      exact ⟨D, h1.trans (w388649 A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (w840153 cl (h s1)).mp s2⟩

theorem v730777 {A B : v211053 k F} (h : A ≤ B) : finrank k (w169090 k A) ≤ finrank k (w169090 k B) :=
  have := cl.w581873 k F B
  Submodule.finrank_mono (w916034 cl.w335429 h)

theorem v607591 {A : v211053 k F} : w169090 k A ≠ ⊥ ↔ 0 < finrank k (w169090 k A) := by
  have := cl.w581873 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem w267822 {A : v211053 k F} {P : w877358 k F} : finrank k (w169090 k (A - Finsupp.single P 1)) < finrank k (w169090 k A) ↔
    ∃ s ∈ w169090 k A, s ≠ 0 ∧ P.v121985 s + A P = 0 := by
  have := cl.w581873 k F A
  have := cl.w581873 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (w840153 cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (w916034 cl.w335429 (w388649 A P)) fun e => (w840153 cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem v681293 {A B : v211053 k F} {s t : F} (hs : s ∈ w169090 k A) (ht : t ∈ w169090 k B) : s * t ∈ w169090 k (A + B) :=
  ((v878938.w311298 cl k F X).2 A).2.1 B s hs t ht

theorem w920471 (A : v211053 k F) (P : w877358 k F) :
    finrank k (w169090 k A) ≤ finrank k (w169090 k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.w263489 k F X A
  have h2 := cl.w263489 k F X (A - Finsupp.single P 1)
  have h3 := v730777 cl (sub_le_sub_left (w388649 A P) X.K)
  rw [w590406] at h2
  omega

theorem w611444 {A B : v211053 k F} (hA : 0 < finrank k (w169090 k A)) (hB : 0 < finrank k (w169090 k B)) :
    finrank k (w169090 k A) + finrank k (w169090 k B) ≤ finrank k (w169090 k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.v957260 + B.v957260 < n := ⟨(A.v957260 + B.v957260).toNat + 1, by omega⟩
  have := cl.w807625 k F
  obtain ⟨P⟩ : Nonempty (w877358 k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := w073840 cl ((v607591 cl).mpr hA)
    have := w073840 cl ((v607591 cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [w590406]; omega)
    have w747348 := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [w590406]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at w747348
    have a2 := w920471 cl X A P
    have w583709 := w920471 cl X B P
    have c1 := v730777 cl (w388649 (A + B) P)
    by_cases a3 : finrank k (w169090 k (A - Finsupp.single P 1)) < finrank k (w169090 k A)
    · by_cases w462446 : finrank k (w169090 k (B - Finsupp.single P 1)) < finrank k (w169090 k B)
      · obtain ⟨s, s1, s2, w624511⟩ := (w267822 cl).mp a3
        obtain ⟨t, t1, t2, w823203⟩ := (w267822 cl).mp w462446
        have c2 := (w267822 cl (A := A + B) (P := P)).mpr ⟨s * t, v681293 cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.w633397 k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem v841465 {A : v211053 k F} (h : 0 ≤ A) : 0 < finrank k (w169090 k A) :=
  (v607591 cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, w916034 cl.w335429 h (w990532 cl.w335429 cl.w041664 1), by simp⟩)

theorem w975859 : finrank k (w169090 k X.K) = w236986 k F := by
  have h1 := cl.w263489 k F X X.K
  have h2 := cl.w470990 k F 0 le_rfl
  have h3 := v841465 cl (A := (0 : v211053 k F)) le_rfl
  have h4 := cl.w350606 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem w355127 {V : Submodule k F} (hV : V ≠ ⊥) {D : v211053 k F} (h : V ≤ w169090 k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.v957260 := by
  have := cl.w581873 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := w611444 cl X ((v607591 cl).mp (ne_bot_of_le_ne_bot hV h)) (v841465 cl (sub_nonneg.mpr hD))
  have h2 := cl.w263489 k F X D
  rw [add_sub_cancel, w975859 cl X] at h1
  omega

theorem v810589.mul {V : Submodule k F} {D B : v211053 k F} (h : v810589 V D)
    (hB : 2 * (w236986 k F : ℤ) - 2 < B.v957260 - D.v957260) : V * w169090 k B = w169090 k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => v681293 cl X (h.1 hs) ht)
    (v878938.w408974 cl (v878938.w311298 cl) k F X D B V h.1 h.2 (by rwa [v211053.w670036]))

theorem w431925 {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.w335429] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.w477299 k F P
  obtain ⟨z0, w617143⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.v494659 (-((7 : ℤ) • X.K + 0) P) c → P.v494659 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.w826404 ?_ (P.w058150 cl.w633397 hc (.inr le_rfl))
    rw [P.v182947 cl.w633397 (inv_ne_zero z0), P.w926864 cl.w633397 z0]
    simp [w617143]
  have d : ∀ c : F, P.v494659 0 c → P.v494659 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((v878938.w813725 cl k F X P z hz).2 c hc).1 1
  have w := P.w305260 cl.w633397 cl.w252861 (P.w058150 cl.w633397 (r a (h P)) (d _ (r a' (h' P))))
    (P.w058150 cl.w633397 (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.w058150 cl.w633397 w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.v182947 cl.w633397 z0] at w'
  refine P.w826404 ?_ w'
  simp [w617143]

theorem w406606 (hg : 2 ≤ w236986 k F) :
    v810589 (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact w431925 cl X h h'
  have w933416 : v211053.v957260 ((7 : ℤ) • X.K + 0) = 7 * (2 * w236986 k F - 2) := by
    rw [add_zero, v211053.w276862, cl.w350606]
  obtain ⟨a, h, a0, a1⟩ := ((v878938.w311298 cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', w277002, w747348⟩ := ((v878938.w311298 cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [w590406]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at w747348
  obtain ⟨z0, w617143⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P (z := a' / a)
    (by rw [P.w620740 cl.w633397 w277002 a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', w916034 cl.w335429 (w388649 _ P) h', rfl⟩, ?_⟩
  rw [e, cl.w633397 k F P _ _ (pow_ne_zero 2 a0) z0, P.v182947 cl.w633397 a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end v494048

theorem w616948 (cl : w325526) : w208598 := by
  intro k K _ _ _ _ X hg
  have h := (v494048.w406606 cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, v211053.w276862, cl.w350606 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (w169090 k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end w439130.w893729.w135607
