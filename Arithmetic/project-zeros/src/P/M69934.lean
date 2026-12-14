module

public import P.M23373
public import P.M26432

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w322504
open w903466
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : w322504.{u} R} (φ : M.tov747052.Hom N.tov747052) {ι : Type} [Fintype ι]

theorem w346664 (h : ∀ A : M.Sub ι, w553964 (M := N) (φ.app ι A) = w553964 A) (A B : M.Sub ι) :
    w919496.v560712 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = w919496.v560712 A B := by
  unfold w919496.v560712
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, w230914, w230914, h, h,
    w230914, w230914]

theorem w166532 (h : ∀ A : M.Sub ι, w553964 (M := N) (φ.app ι A) = w553964 A) :
    Function.Injective (φ.app ι) := fun A B e =>
  w919496.w015167 (by rw [← w346664 φ h, e, w919496.w445792])

theorem w315712 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem w108536 {ψ : M.tov747052.Hom N.tov747052} {𝒰 : Set (M.Sub Unit)} (hgen : M.w056596 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, w553964 (M := N) (φ.app ι A) = w553964 A)
    (hψ : ∀ A : M.Sub ι, w553964 (M := N) (ψ.app ι A) = w553964 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, v747052.v968609 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.w169061, ψ.w169061, ha]
    | comap t _ ha => rw [φ.w884161, ψ.w884161, ha]
  have hA : A ∈ M.w056596 𝒰 ι := hgen ▸ Set.mem_univ A
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (w919496.w678893 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := w919496.w654087 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [w346664 φ hφ, hw hB, w346664 ψ hψ, w919496.w640794 B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A)

theorem w314965 (x y : M.F) : w530770 (w842033 φ h x) (w842033 φ h y) = w530770 x y := w948989 φ h x y

theorem w028751 (x : M.F) : (w842033 φ h x).v463997 = x.v463997 := by
  simp only [w560912.v463997, w186187]

theorem w699730 {x y : M.F} : w560912.w880964 (w842033 φ h x) (w842033 φ h y) ↔ w560912.w880964 x y := by
  unfold w560912.w880964
  rw [← w127528, ← w608777 φ h]
  exact (w483992 φ h).injective.eq_iff

private theorem w437624 (S : M.Sub Unit) : w560912.v777704 (φ.app Unit S) = w842033 φ h (w560912.v777704 S) :=
  by unfold w842033; rw [w560912.w051598]; rfl

theorem w391645 {n n' x : M.F} (o : w560912.w880964 n n') (k : w560912.w746031 n n' x) :
    w560912.w746031 (w842033 φ h n) (w842033 φ h n') (w842033 φ h x) := by
  intro a
  have w488808 := k a
  unfold w560912.w911999 at w488808 ⊢
  rw [w829031, w437624 φ h, w314965, w314965]
  exact w488808

theorem w156381 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, w842033 φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := w166532 φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have w573381 : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, w230914, w230914, h]
  have hm : w357961.v296260 (M.Sub Unit) = w357961.v296260 (N.Sub Unit) := by
    unfold w357961.v296260
    rw [w230914, w230914, ← h, TopHomClass.map_top]
  have hs : w023178 g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      w143785 := by simp only [w573381]; exact y.w143785
      w394606 := by simp only [w573381, hm]; exact y.w394606 }
  exact ⟨w560912.v376620 g hs, w560912.ext (funext fun a => by rw [w829031]; exact hg a)⟩
end Isometric

section Gen
variable (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem w568828 (A : (M.gen 𝒰).Sub ι) : w553964 (M := M) ((M.w831806 𝒰).app ι A) = w553964 A := rfl

theorem w192982 {A : M.Sub ι} :
    A ∈ Set.range ((M.w831806 𝒰).app ι) ↔ A ∈ M.w056596 𝒰 ι := by
  rw [w242669]

theorem w274566 {A : M.Sub ι} (h : v747052.v968609 𝒰 ι A) : A ∈ M.w056596 𝒰 ι := w684433 h

variable {M 𝒰}
theorem w718762 {N : w322504.{u} R} (φ : M.tov747052.Hom N.tov747052) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : v747052.v968609 𝒰 ι B) : ∃ A, v747052.v968609 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.w169061 t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.v663963 t, .comap t hA, φ.w884161 t A⟩

theorem w407930 {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.w831806 𝒰).app Unit V = U) :
    (M.gen 𝒰).w056596 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← w907047 (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine w056596.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (w602670.v109856 e) ▸ w684433 (.gen hV)
end Gen

end w357961.w322504
