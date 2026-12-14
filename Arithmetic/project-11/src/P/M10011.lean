import P.M25056
import P.M66836

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V.w618655
open Fintype (card)

namespace w344055

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def w149695 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem w540313 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem w988879 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, w408800.v483322.w450958.w672789] at hγ
  have h := w408800.v483322.w450958.w663916 _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem w634712 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, w408800.v483322.w450958.w526300 ((split P).coeff β) ≤
        w408800.v483322.w450958.w526300 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (w408800.v483322.w450958.w097468 Sum.swap P)
  unfold w408800.v483322.w450958.w526300
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, w408800.v483322.w450958.w672789]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, w408800.v483322.w450958.w672789] at h
        exact mem_support_iff.mpr h

theorem w317928 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : v992012 g P) :
    v992012 (g + card Ψ * (g * e)) (w149695 g num den P) := by
  have w220495 : ∀ β ∈ (split P).support,
      v992012 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := w408800.v483322.w450958.w524220 Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := w408800.v483322.w450958.w248387
          (w408800.v483322.w450958.w266155 (hnd f).1 (β f))
              (w408800.v483322.w450958.w266155 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((w988879 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, v992012 g ((split P).coeff β) := fun β =>
    w408800.v483322.w450958.w887712
        (w408800.v483322.w450958.w903527 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (w220495 β hβ).1)
  · change w408800.v483322.w450958.w526300 _ ≤ _
    calc w408800.v483322.w450958.w526300 (w149695 g num den P)
        ≤ ∑ β ∈ (split P).support, w408800.v483322.w450958.w526300 ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (w408800.v483322.w450958.w856059 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (w408800.v483322.w450958.w748342 _ _).trans (Nat.mul_le_mul_left _ (w220495 β
                hβ).2))
      _ ≤ w408800.v483322.w450958.w526300 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (w634712 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem w081013 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (w149695 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← w540313, eval₂_eq', w149695, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((w988879 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end w344055

open w344055 in
theorem w975100 : w344055 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ w307765
  choose num den hnum hden w713276 hrel using hq
  have hnd : ∀ f, v992012 e (num f) ∧ v992012 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => w713276 f)
  refine ⟨w149695 g num den P, w149695 g num den Q, w408800.v483322.w450958.w586498 hsize
      (w317928 hnd hP),
    w408800.v483322.w450958.w586498 hsize (w317928 hnd hQ), ?_, ?_⟩
  · rw [w081013 w q hrel hQ.1]
    exact mul_ne_zero hD w307765
  · rw [w081013 w q hrel hQ.1, w081013 w q hrel hP.1]
    field_simp

end w403962.w820376.v477383
