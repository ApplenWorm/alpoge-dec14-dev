import P.M72512
import P.M19414

noncomputable section
namespace w439130.w078010.w549697
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev w411010 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  v129527 (v129527 S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def w822976 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (v129527 S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((w978851 p ρ x v A q).coeff j)

def w809924 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (v129527 S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (w978851 p ρ x v A q.1.1).coeff q.1.2

def w969777 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (w411010 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * w317477 p (fun _ : κ => m + 1) _ a

def w865698 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    w300491 p (σ ⊕ ν) (w411010 m S ν κ A) :=
  Sum.elim (fun s => w969777 v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        w969777 v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * w969777 v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * w317477 p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (w822976 (m := m) ρ x v A (i, a)) *
      w317477 p (fun _ : κ => m + 1) _ a

private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem w627402 :
    (C : S →+* v129527 S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (v129527 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem w260296 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (w809924 (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, w809924, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem w480034 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (w411010 m S ν κ A)) = algebraMap K (v129527 S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    w260296, MvPolynomial.algebraMap_apply]

private theorem w093886 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (w411010 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, w260296, WittVector.map_coeff]

private theorem w732962 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
      (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) =
        w317477 p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem w343709 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (v129527 S fun _ : ν × A => m + 1) →+* w411010 m S ν κ A)
        (w822976 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) (w978851 p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, w822976, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, w809924]
    exact aeval_X _ _
  · rw [w260296]

private theorem w480151 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
      (w969777 (m := m) v A l) = w356242 p m v l := by
  simp only [w969777, w356242, map_sum, map_mul, w093886, w732962]

private theorem w802077 (x : w300491 p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) (w092630 p K x P) =
      eval₂ (WittVector.map (algebraMap K (v129527 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [w439130.w966260.v542217.w092630, coe_eval₂Hom, map_eval₂, w627402]

private theorem w635687 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    w161160 p m ρ x v (.inl s) = w356242 p m v (.inl s) := by
  simp [w161160, w149587]

private theorem w116723 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    w161160 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (v129527 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + w356242 p m v l) (ρ i) -
      WittVector.map C (w092630 p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1)) (w356242 p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (v129527 S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + w356242 p m v l)) ?_ ?_)
  · simp only [w161160, w149587, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem w841822 {ι : Type} (d : v174850 fun _ : ι => m + 1) :
    v957260 p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : v973332 fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem w375461 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
      (w865698 ρ x v A l) = w161160 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [w865698, Sum.elim_inl]
    rw [w480151, w635687]
  | inr i =>
    rw [w116723]
    simp only [w865698, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      w480034, w093886, w480151, w732962, w343709,
      ← w802077, w978851]
    have hsum : ∑ l, WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1)
          (w092630 p K x (pderiv l (ρ i))) * w356242 p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1)
          (w092630 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            w317477 p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1)
          (w092630 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            w317477 p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1)
          (w092630 p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            w317477 p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [w356242, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem w407362 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : v174850 fun _ : σ ⊕ ν => m + 1) (I : v174850 fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v) (monomial I' 1)).coeff I =
      w809924 ρ x v A ((ev (v129527 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (w865698 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (w375461 (m := m) ρ x v A)
  rw [← hN]
  have w000881 : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom)
        (w865698 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (w809924 (m := m) ρ x v A).toRingHom
        (ev (v129527 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (w865698 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [w000881, coeff_map]
  rfl

theorem w333327 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : v129527 S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    w809924 ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), w538327 p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, w513829⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have w295639 : w809924 ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (w978851 p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [w809924, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [w295639]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) w513829
  have w795580 := w841822 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [w360719, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, w795580]
  · rw [w271546, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, w795580]
end Frame

end w439130.w078010.w549697

end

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

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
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
  have hS : ∀ s : WittVector p S, w265480 p m Φ ω 0
      (WittVector.map (algebraMap S (w411010 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (w411010 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (v129527 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, w265480 p m Φ ω 0
      (WittVector.map (algebraMap K (w411010 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (w411010 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (v129527 S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have w320660 : ∀ a ∈ A, w265480 p m Φ ω Γ (w317477 p (fun _ : κ => m + 1)
      (v129527 S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine w265480.w317477 hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have w613174 : ∀ a ∉ A, w265480 p m Φ ω (Γ + 1)
      (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := by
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
  have hx : ∀ l, w265480 p m Φ ω 0 (WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) :=
      fun l => hS _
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

end
