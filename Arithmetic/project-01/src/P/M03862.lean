import P.M44696
import P.M47639

noncomputable section
namespace w439130.w078010.w549697
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

private def w756706 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section w455558
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem w497865 (p m : ℕ) (μ : Type) :
    w362898 (w739323 (μ := μ) p m (w756706 K S)) := by
  apply w469935
  · intro U a b hab
    unfold w756706
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [w756706]
  · intro a b U U'
    unfold w756706
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem w521309 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : v129527 S fun _ : μ => m + 1) : f ∈ w739323 p m (w756706 K S) n := by
  refine fun d => ?_
  unfold w756706
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem w238271 {p m : ℕ} {μ : Type} {n : ℤ} {f : v129527 S fun _ : μ => m + 1}
    (hf : f ∈ w739323 p m (w756706 K S) n) {d : v174850 fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : v973332 fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold w756706 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem w223637 {p m : ℕ} {μ : Type} (w : v973332 fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : v129527 S fun _ : μ => m + 1) ∈ w739323 p m (w756706 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold w756706
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end w455558

private theorem w331245 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (fun w : v973332 fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, w731930 p I a : ℕ) : ℤ) := by
  simp only [index, w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem w488312 {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : v174850 fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : v973332 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, w731930 p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem w299399 [DecidableEq σ] [DecidableEq ν] (hSub : v697191) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : v174850 fun _ : σ ⊕ ν => m + 1)
    (I : v174850 fun _ : κ => m + 1) (d : v174850 fun _ : ν × A => m + 1)
    (h : ((ev (v129527 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (w865698 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, w731930 p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, w731930 p I a +
      Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (v129527 S fun _ : ν × A => m + 1) := w739323 p m (w756706 K S)
  have hΦ : w362898 Φ := w497865 p m (ν × A)
  let ω : (v973332 fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (v129527 S fun _ : ν × A => m + 1),
      w265480 p m Φ ω 0 (WittVector.map (C : _ →+* w411010 m S ν κ A) s) := fun s =>
    w265480.v629719 s fun j _ => w521309 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, w265480 p m Φ ω 0 (WittVector.map (algebraMap S (w411010 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (w411010 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (v129527 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, w265480 p m Φ ω 0 (WittVector.map (algebraMap K (w411010 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (w411010 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (v129527 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have w320660 : ∀ a ∈ A, w265480 p m Φ ω Γ (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine w265480.w317477 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have w613174 : ∀ a ∉ A, w265480 p m Φ ω (Γ + 1) (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine w265480.w317477 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have w583871 : ∀ a, w265480 p m Φ ω Γ (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact w320660 a ha
    · exact w265480.mono hΦ (by omega) (w613174 a ha)
  have w760459 : ∀ l, w265480 p m Φ ω Γ (w969777 v A l) := by
    intro l
    refine w265480.v078602 hSub hΦ _ _ fun a _ => ?_
    exact w265480.mono hΦ (by omega) (w265480.mul hSub hΦ (hS (v l a)) (w583871 a))
  have hx : ∀ l, w265480 p m Φ ω 0 (WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) := fun l => hS _
  have w674493 : ∀ q, w265480 p m Φ ω 1 (WittVector.map (C : _ →+* w411010 m S ν κ A)
      (w822976 (m := m) ρ x v A q)) := by
    intro q
    refine w265480.v629719 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [w822976, WittVector.coeff_mk, dif_pos hj']
    refine w223637 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have w462405 : ∀ l, w265480 p m Φ ω (γ l) (w865698 ρ x v A l) := by
    rintro (s | i)
    · exact w760459 (.inl s)
    · have hT := (w265480.v393700 hSub hΦ (WittVector.map (algebraMap K (w411010 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) (w969777 v A) hK hx
        (Int.natCast_nonneg Γ) w760459 (ρ i)).2
      show w265480 p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (w265480.add hSub hΦ (w265480.add hSub hΦ (w265480.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine w265480.v078602 hSub hΦ _ _ fun a ha => ?_
        have h0 : w265480 p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (w411010 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (w411010 m S ν κ A)) (v l a)) :=
          w265480.v078602 hSub hΦ _ _ fun l _ =>
            w265480.mono hΦ (by omega) (w265480.mul hSub hΦ (w265480.eval hSub hΦ _ _ hK hx _) (hS _))
        exact w265480.mono hΦ (by omega) (w265480.mul hSub hΦ h0 (w613174 a (Finset.mem_compl.1 ha)))
      · refine w265480.v078602 hSub hΦ _ _ fun a _ => ?_
        exact w265480.mono hΦ (by omega) (w265480.mul hSub hΦ (w674493 (i, a)) (w320660 a a.2))
  have hM := w265480.v466343 hSub hΦ γ (w865698 ρ x v A) w462405 I' I
  have h0 := w238271 hM h
  rw [w331245 hΓ A I, w488312 hΓ I'] at h0
  omega

end w439130.w078010.w549697
