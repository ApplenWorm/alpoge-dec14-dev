module

public import P.M52918

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R]

theorem Sub.w217642 {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.v663963 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.v663963 k ⊥ ⊓ Sub.v663963 p ⊥ :=
  Sub.ext fun x => by
    simp [w668979, funext_iff, Sum.forall, and_comm]

theorem w149267 (M N : v747052.{u} R) : ∃ (P : v747052.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → v747052.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := w067320 (N := F) true
  obtain ⟨ψ, hψ⟩ := w067320 (N := F) false
  exact ⟨v747052.v361912 F, φ, ψ, fun A B =>
    ⟨w816899 fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end v747052

namespace w322504
open v747052
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem w409253 (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    w553964 ((S ⊓ Sub.v663963 k ⊥).map p : M.Sub ι) =
      w553964 (S.map (Matrix.fromRows p k) : M.Sub _) - w553964 (S.map k : M.Sub κ) := by
  have h1 := w361357 (Matrix.fromRows p k) S
  rw [Sub.w217642, ← inf_assoc] at h1
  linarith [w361357 k S, w361357 p (S ⊓ Sub.v663963 k ⊥)]

theorem w392540 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.v361912 U).map t = (⨆ i, Sub.v345744 (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [w191203 (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    w553964 (M := M) (⨆ i, Sub.v345744 (fun k => t k i) (U (a i))) =
      w553964 (M := N) (⨆ i, Sub.v345744 (fun k => t k i) (V (a i))))
include hU hV h

theorem w925676 {P : v747052.{u} R} (φ : P.Hom M.tov747052) (ψ : P.Hom N.tov747052) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : v968609 (Set.range W) ι A) : w553964 (M := N) (ψ.app ι A) = w553964 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.v666667
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.w922136, hU], by rw [ho, Hom.w922136, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      w553964 (M := N) ((Sub.v361912 fun j => V (a j)).map t) =
        w553964 (M := M) ((Sub.v361912 fun j => U (a j)).map t) := fun t => by
    rw [w392540, w392540, h a fun k i => t k ((), i)]
  simp only [Hom.w169061, Hom.w102243, Hom.w884161, Hom.w696044, Hom.w683917, ha]
  rw [w409253, w409253, key, key]

theorem w876884 (hgen : ∀ (ι : Type) [Fintype ι],
      w919496.v510590 (L := M.Sub ι) {A | v968609 (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.tov747052.Hom N.tov747052, (∀ j, χ.app Unit (U j) = V j) ∧ w289513 χ := by
  obtain ⟨P, φ, ψ, hP⟩ := v747052.w149267 M.tov747052 N.tov747052
  choose W hW using fun j => hP (U j) (V j)
  have hC := w922635 (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.v956908.Sub ι) => w925676 hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.v789748.subset ⟨A, rfl⟩)
  have hd : v747052.Hom.v527894 (N := M.tow961244.tow924590) (φ.comp hC.v926054) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.w146985 φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.v926054.app ι) := hC.v789748.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.v179357, hA, w903916, w903916,
      ← ENNReal.ofReal_add (w919496.w858848 _ _) (w919496.w858848 _ _), ← w919496.w189959,
      w919496.w640794]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨w366450, w827054⟩, -⟩ := hd.v973109 (P := N.tow961244) (ψ.comp hC.v926054) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, w903916, w919496.rel, Hom.v179357, ← Hom.w102243,
        w230914, hlg]
  refine ⟨χ, fun j => ?_, w214131 fun ι _ A B => by rw [w827054, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.v926054.app Unit) :=
    hC.v789748.symm.subset (v968609.gen ⟨j, rfl⟩)
  simpa only [Hom.v179357, hA, hW] using w366450 Unit A
end Tagged
end w322504

end w357961
