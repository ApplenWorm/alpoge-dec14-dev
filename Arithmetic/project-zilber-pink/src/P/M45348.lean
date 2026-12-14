import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M98714
import P.M57215
import P.M49573
import P.M39092
import P.M20016
import P.M49829
import P.M94737
import P.M45098
import P.M13686

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w001054 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((w095299 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((w095299 φ H h) ^ (k + 1)) x : A)
        = (((w095299 φ H h) ^ k) (w095299 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma w551087 (σ : Gal(M/K)) (k : ℕ) (x : Additive (w535017 M)) :
    ((((((w749650 (w552129 K M σ) (w535017 M) (w758583 σ)) ^ k) x).toMul :
      w535017 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : w535017 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((w749650 (w552129 K M σ) (w535017 M) (w758583 σ)) ^ (k + 1)) x).toMul :
          w535017 M) : Mˣ) : M)
        = ((((((w749650 (w552129 K M σ) (w535017 M) (w758583 σ)) ^ k)
            (w749650 (w552129 K M σ) (w535017 M) (w758583 σ) x)).toMul :
            w535017 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : w535017 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : w535017 M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem w217130 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    w878995 (w749650 (w552129 K M σ) (w535017 M) (w758583 σ)) (Module.finrank K M) ∧
      w020314 (w749650 (w552129 K M σ) (w535017 M) (w758583 σ))
        (Module.finrank K M) = (2 ^ (w685162 K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with w910356
  set σA := w749650 (w552129 K M σ) (w535017 M) (w758583 σ) with w492202
  set σS := w095299 (w177461 (w214599 K M σ)) (w258399 (InfinitePlace M))
    (w657929 _) with w413779
  have hn : σ ^ n = 1 := by
    rw [w910356, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (w551087 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, w062132, hψ⟩ := w828432 σ
  set T := AddCommGroup.torsion (Additive (w535017 M)) with w921673
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set w853791 := w095299 σA T hT with w940100
  have : Finite T := w488828
  have w313674 : w853791 ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (w001054 σA T hT n t).trans (by rw [hA]; rfl)
  set w485390 : AddMonoid.End (w258399 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS w853791 with w775050
  set Φ : w258399 (InfinitePlace M) × T →+ Additive (w535017 M) := ψ.coprod T.subtype with w868421
  have hΦ : ∀ p, Φ (w485390 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((w853791 t : T) : Additive (w535017 M)) = σA (ψ f + (t : Additive (w535017 M)))
    rw [map_add, w062132 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (w535017 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (w535017 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (w535017 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with w234909
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨w485390 p, hΦ p⟩
  set w417213 := w095299 σA H hH with w242735
  have : H.FiniteIndex := by
    have := w224309 ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [w868421]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [w868421]⟩
  obtain ⟨w906767, w006533⟩ := w237291 σA n hA H w417213 (fun _ => rfl)
  let e : (w258399 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (w485390 a) = w417213 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := w130122 w485390 w417213 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := w479742 σS w853791 w485390 (fun _ => rfl) n
  obtain ⟨⟨w404670, w857782⟩, w679150⟩ := w513753 w853791 n w313674
  obtain ⟨⟨hS0, hS1⟩, w569101⟩ := w830931 σ hσ
  let w085608 : v019152 w417213 n ≃ v019152 σS n × v019152 w853791 n := (e0.symm.trans p0).toEquiv
  let f1 : w881043 w417213 n ≃ w881043 σS n × w881043 w853791 n := (e1.symm.trans p1).toEquiv
  have hfH : w878995 w417213 n := ⟨Finite.of_equiv _ w085608.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨w906767.mp hfH, ?_⟩
  rw [← w006533, ← w569101]
  have c0 : Nat.card (v019152 w417213 n) = Nat.card (v019152 σS n) * Nat.card (v019152 w853791 n) := by
    rw [Nat.card_congr w085608, Nat.card_prod]
  have c1 : Nat.card (w881043 w417213 n) = Nat.card (w881043 σS n) * Nat.card (w881043 w853791 n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (w881043 w853791 n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := w881043 w853791 n)).ne'
  have hb : (Nat.card (v019152 w853791 n) : ℚ) = Nat.card (w881043 w853791 n) := (div_eq_one_iff_eq hd).mp w679150
  unfold w020314
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end v502187

end w836705

end w507089

end v648205
