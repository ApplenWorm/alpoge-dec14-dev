module

public import P.M52918

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R]

theorem Sub.w217642 {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.v663963 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.v663963 k ⊥ ⊓ Sub.v663963 p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.v105341, Submodule.mem_inf, Sub.v205885, Sub.v254729, Submodule.mem_bot, w668979,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem w149267 (M N : v747052.{u} R) : ∃ (P : v747052.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := w067320 (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := w067320 (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨w816899 (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end v747052

namespace w322504
open v747052
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w409253 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    w553964 ((S ⊓ Sub.v663963 k ⊥).map p : M.Sub ι) =
      w553964 (S.map (Matrix.fromRows p k) : M.Sub _) - w553964 (S.map k : M.Sub κ) := by
  have h₁ := w361357 k S
  have h₂ := w361357 (Matrix.fromRows p k) S
  have h₃ := w361357 p (S ⊓ Sub.v663963 k ⊥)
  rw [Sub.w217642, ← inf_assoc] at h₂
  linarith

theorem w392540 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.v361912 U).map t = (⨆ i, Sub.v345744 (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (w191203 (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    w553964 (M := M) (⨆ i, Sub.v345744 (fun k => t k i) (U (a i))) = w553964 (M := N) (⨆ i, Sub.v345744 (fun k => t k i) (V (a i))))
include hU hV h

theorem w925676 {P : v747052.{u} R} (φ : P.Hom M.tov747052) (ψ : P.Hom N.tov747052) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : v968609 (Set.range W) ι A) : w553964 (M := N) (ψ.app ι A) = w553964 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.v666667
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.w922136, hU], by rw [e, ψ.w922136, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.w169061, Hom.w102243, Hom.w884161, Hom.w696044, Hom.w683917, ha, ha', w409253,
    w392540]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem w876884 (hgen : ∀ (ι : Type) [Fintype ι],
      w919496.v510590 (L := M.Sub ι) {A | v968609 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.tov747052.Hom N.tov747052, (∀ j, χ.app Unit (U j) = V j) ∧ w289513 χ := by
  obtain ⟨P, φ, ψ, pair⟩ := w149267 M.tov747052 N.tov747052
  choose W hφ hψ using fun j => pair (U j) (V j)
  have w395860 := w922635 (Set.range W)
  have word : ∀ ι [Fintype ι] A, v968609 (Set.range W) ι (w395860.v926054.app ι A) := fun ι _ A =>
    w395860.v789748.le ⟨A, rfl⟩
  have dense : Hom.v527894 (N := M.tow924590) (φ.comp w395860.v926054) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, w456419⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.w146985 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := w395860.v789748.ge hA'
    refine ⟨A'', lt_trans ?_ w456419⟩
    rw [w903916, w903916, ← ENNReal.ofReal_add (w919496.w858848 ..) (w919496.w858848 ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← w919496.w189959, w919496.w640794]
    exact d
  have w118672 : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp w395860.v926054).app ι A) ((ψ.comp w395860.v926054).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp w395860.v926054).app ι A) ((φ.comp w395860.v926054).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, w903916, w903916, w919496.rel, w919496.rel, ← Hom.w102243,
      ← Hom.w102243]
    simp only [w230914, Hom.v179357, w925676 hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.v527894.v973109 (N := M.tow961244) (P := N.tow961244) dense (ψ.comp w395860.v926054) 1 w118672
  refine ⟨χ, fun j => ?_, w214131 fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := w395860.v789748.ge (v968609.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.v179357, Hom.v179357, hA, hφ, hψ] at this
end Tagged
end w322504

end w357961
