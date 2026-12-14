module

public import P.M96269
public import P.M97898
import P.M24591
import P.M19928

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R]
structure v821677 {I : Type} (𝒰 : Ultrafilter I) (M : I → w322504.{u} R) (N : w322504.{u} R) where
  hom : (v747052.v361912 fun i => (M i).tov747052).Hom N.tov747052
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  w694423 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (v747052.v361912 fun i => (M i).tov747052).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      w553964 (M := N) (hom.app ι A) = w973788 𝒰 fun i => w553964 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).v296260 ≤ C

private theorem w757256 {I ι : Type} {M : I → v747052.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (v747052.v361912 M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = v747052.w816899 S :=
  v747052.Sub.ext fun x => by rw [h, v747052.w383104]

theorem w406600 {I : Type} (𝒰 : Ultrafilter I) (M : I → w322504.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).v296260 ≤ C) : ∃ N, Nonempty (v821677 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := w708050.w188710 𝒰 (fun i => (M i).tow924590)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.tov747052.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [v747052.w302303, v747052.w326077, v747052.Hom.w922136, v747052.Hom.w696044] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : w322504.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, w694423 := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [v747052.w326077, v747052.Hom.w696044, ← w757256 hA] at key
  exact (w364654 ((ENNReal.tendsto_toReal (w306537 (M := N') _ _)).comp key)).symm

theorem w544664 {I : Type} (𝒰 : Ultrafilter I) (M : I → w322504.{u} R) (C : ℝ)
    (h : ∀ i, (M i).v296260 ≤ C) :
    ∃ N, Nonempty (v821677 𝒰 M N) :=
  w406600 𝒰 M C (Filter.Eventually.of_forall h)

theorem w829093 {I : Type} (𝒰 : Ultrafilter I) (M : I → w924590.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : w961244.{u} R) (φ : (v747052.v361912 fun i => (M i).tov747052).Hom N.tov747052),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (v747052.w816899 S)) (φ.app ι (v747052.w816899 T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact w708050.w188710 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem w415393 {I : Type} (𝒰 : Ultrafilter I) (M : I → w924590.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : w961244.{u} R) (φ : (v747052.v361912 fun i => (M i).tov747052).Hom N.tov747052),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι) (A B : (v747052.v361912 fun i => (M i).tov747052).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := w829093 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => w757256 hA ▸ w757256 hB ▸ hlim ι S T⟩

namespace v821677
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{u} R} {N : w322504.{u} R} (U : v821677 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def v500975 (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (v747052.w816899 S)
theorem w303562 (S : ∀ i, (M i).Sub ι) : w553964 (U.v500975 S) = w973788 𝒰 fun i => w553964 (S i) :=
  U.w694423 ι S _ fun _ => v747052.w383104
theorem w576980 : Function.Surjective (U.v500975 : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨v747052.w596042 A, by rw [v500975, v747052.w444222]⟩
theorem w341674 (S T : ∀ i, (M i).Sub ι) : U.v500975 (S ⊓ T) = U.v500975 S ⊓ U.v500975 T := by
  rw [v500975, v747052.w591502, v747052.Hom.w102243]; rfl
theorem w620613 (S T : ∀ i, (M i).Sub ι) : U.v500975 (S ⊔ T) = U.v500975 S ⊔ U.v500975 T := by
  rw [v500975, v747052.w543126, v747052.Hom.w107827]; rfl
theorem w263658 : U.v500975 (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [v500975, v747052.w302303, v747052.Hom.w922136]
theorem w971601 : U.v500975 (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [v500975, v747052.w326077, v747052.Hom.w696044]
theorem w170083 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.v500975 (fun i => (S i).map t) = (U.v500975 S).map t := by
  rw [v500975, v500975, v747052.w466645, U.hom.w169061]
theorem w239347 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.v500975 (fun i => (S i).v663963 t) = (U.v500975 S).v663963 t := by
  rw [v500975, v500975, v747052.w797968, U.hom.w884161]
theorem w894433 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.v500975 (fun i => (S i).w530411 (T i)) = (U.v500975 S).w530411 (U.v500975 T) := by
  rw [v500975, v500975, v500975, ← v747052.Hom.w077665]
  exact congrArg _ (v747052.Sub.ext fun x => by simp only [v747052.w383104, v747052.Sub.w509559, forall_and])
theorem w624431 (S : ∀ i, (M i).Sub Unit) : U.v500975 (fun i => (S i).pow ι) = (U.v500975 S).pow ι := by
  rw [v500975, v500975, w708050.w817572, v747052.Hom.w048967]
include U in
theorem w947694 (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), w357961.v296260 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [w414012]; gcongr⟩
def w521594 (ι : Type) [Fintype ι] : w694147.v821677 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.v500975, map_sup' := U.w620613, map_inf' := U.w341674 }
  surj := U.w576980
  w165905 := fun a => (w230914 _).trans (U.w303562 a)
  bdd := U.w947694 ι
@[simp] theorem w900735 (S : ∀ i, (M i).Sub ι) : (U.w521594 ι).cls S = U.v500975 S := rfl
theorem w566827 : Monotone (U.v500975 (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (v747052.w201386.2 h)
theorem w987675 {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.v500975 S = U.v500975 T :=
  (U.w521594 ι).w987675 h
include U in
theorem w702817 : Tendsto (fun i => (M i).v296260) 𝒰 (𝓝 N.v296260) := by
  simpa only [w948958] using (U.w521594 Unit).w702817
end v821677
end w322504

end w357961
