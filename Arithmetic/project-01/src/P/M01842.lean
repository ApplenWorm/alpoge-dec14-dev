import Mathlib
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w868203

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def w265480 (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem w826480 {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ w265480 A g N) :
    p ∈ w265480 A g N' := by
  rw [w265480, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem w156803 {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ w265480 A g N) (hq : q ∈ w265480 A g N') :
    p * q ∈ w265480 A g (N + N') := by
  classical
  rw [w265480, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem w275703 (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ w265480 A g 0 := by
  classical
  rw [w265480, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem w932924 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ w265480 A g (g x) := by
  classical
  rw [w265480, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem w962600 {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ w265480 A g N) (n : ℕ) :
    p ^ n ∈ w265480 A g (n * N) := by
  induction n with
  | zero => simpa using w275703 (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w156803 ih hp

theorem w619225 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ w265480 A g (a i)) : (∏ i ∈ t, f i) ∈ w265480 A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w275703 (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w156803 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w896025 {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ w265480 B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ w265480 A g N) :
    φ p ∈ w265480 B g' N' := by
  rw [w265480, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem w420048 {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ w265480 A g N) :
    pderiv x p ∈ w265480 A g N := by
  classical
  refine w896025 (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, w265480, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem w461589 {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ w265480 A g 0) :
    Polynomial.aeval q P ∈ w265480 A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact w826480 (Nat.zero_le _) (by simpa using w962600 hq i)

theorem w211088 {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ w265480 A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [w265480, mem_restrictSupport_iff]
  rfl

end Graded

def w954593 (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ w990159 J}

def w787074 : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem w861663 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ w990159 J :=
  ⟨i, hi, Or.inl rfl⟩

theorem w159392 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ w990159 J :=
  ⟨i, hi, Or.inr rfl⟩

theorem w902973 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : w315688 i ∈ w265480 (w954593 J) w787074 1 :=
  w932924 (g := w787074) (fun k hk => by cases hk; exact w861663 hi)

theorem w710499 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : w188252 i ∈ w265480 (w954593 J) w787074 1 :=
  w932924 (g := w787074) (fun k hk => by cases hk; exact w159392 hi)

theorem w687570 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : w381392 i ∈ w265480 (w954593 J) w787074 N :=
  w826480 (Nat.zero_le _) (w932924 (g := w787074) (fun k hk => by cases hk))

theorem w777535 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : w959806 i ∈ w265480 (w954593 J) w787074 N :=
  w826480 (Nat.zero_le _) (w932924 (g := w787074) (fun k hk => by cases hk))

theorem w576279 (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    w733580 l i ∈ w265480 (w954593 J) w787074 3 := by
  have h1 : w188252 i - w959806 i ∈ w265480 (w954593 J) w787074 1 := Submodule.sub_mem _ (w710499 hi) (w777535 i)
  have h2 : w315688 i - w381392 i ∈ w265480 (w954593 J) w787074 1 := Submodule.sub_mem _ (w902973 hi) (w687570 i)
  have h3 : MvPolynomial.C (v150566 l) + w315688 i + w381392 i ∈ w265480 (w954593 J) w787074 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (w826480 (Nat.zero_le _) (w275703 _)) (w902973 hi))
      (w687570 i)
  have := w156803 h3 (w962600 h2 2)
  exact Submodule.sub_mem _ (w826480 (by norm_num) (w962600 h1 2)) this

theorem w152248 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : v037641 l J D F ∈ w265480 (w954593 J) w787074 (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (w315688 i - w381392 i) ^ (2 * D - 2 * m i) * w733580 l i ^ m i else w381392 i ^ m i) ∈
        w265480 (w954593 J) w787074 (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : w315688 i - w381392 i ∈ w265480 (w954593 J) w787074 1 := Submodule.sub_mem _ (w902973 hi) (w687570 i)
      refine w826480 ?_ (w156803 (w962600 h2 _) (w962600 (w576279 l hi) _))
      omega
    · exact w826480 (Nat.zero_le _) (by simpa using w962600 (w687570 (J := J) (N := 0) i) (m i))
  have := w619225 Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using w156803 (w275703 (A := w954593 J) (g := w787074) (F.coeff m)) this

theorem w673701 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : w605389}
    (hq : q ∈ w265480 (w954593 J) w787074 N) : w511744 Λ i q ∈ w265480 (w954593 J) w787074 N := by
  simp only [w511744, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := w156803 (w777535 (J := J) (N := 0) i) (w420048 (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := w156803 (w461589 (N := 0) (Polynomial.derivative (Λ.w249014 i)) (w687570 (J := J) (N := 0) i))
      (w420048 (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem w873814 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : w605389}
    (hq : q ∈ w265480 (w954593 J) w787074 N) : w279820 Λ v q ∈ w265480 (w954593 J) w787074 N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • w511744 Λ i) q ∈ w265480 (w954593 J) w787074 N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (w673701 Λ j hq)) ih
  exact key Finset.univ

theorem w090458 {l : ℂ} (Λ : v885827 l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : w605389}
    (hq : q ∈ w265480 (w954593 J) w787074 N) : w104618 Λ κ q ∈ w265480 (w954593 J) w787074 N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : w605389), r ∈ w265480 (w954593 J) w787074 N →
      (⇑(w279820 Λ v))^[k] r ∈ w265480 (w954593 J) w787074 N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact w873814 Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem w059645 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem w621152 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem w757147 {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : w605389}
    (hq : q ∈ w265480 (w954593 J) w787074 N) : spec a q ∈ w265480 (w990159 J) (fun _ => 1) N := by
  classical
  refine w896025 (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ w265480 (w990159 J) (fun _ => 1) (s x * w787074 x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [w059645]
      by_cases hk : k ∈ w990159 J
      · have := w962600 (w932924 (A := w990159 J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [w787074, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using w275703 (A := w990159 J) (g := fun _ => 1) (1 : ℂ)
    · rw [w621152]
      have := w962600 (w275703 (A := w990159 J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [w787074, Sum.elim_inr, mul_zero] using this
  have := w619225 s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * w787074 x = Finsupp.weight w787074 s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := w156803 (w275703 (A := w990159 J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact w826480 hw h2

theorem w453487 {J : Finset (Fin 4)} {N : ℕ} {b : w704041} (hb : b ∈ w265480 (w990159 J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (w990159 J) ∧ b.totalDegree ≤ N := by
  rw [w211088] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, w453312⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp w453312) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end w733392.w556726.w868203

namespace w733392.w556726

open w733392.w556726.Z w733392.w556726.w868203

theorem w348067 : Z.w181284 := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact w453487 (w757147 _ (w090458 Λ κ (w152248 l J D F hF)))

end w733392.w556726

