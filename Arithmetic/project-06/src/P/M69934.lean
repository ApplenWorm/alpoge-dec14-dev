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
  change w553964 (M := N) (φ.app ι A ⊔ φ.app ι B) - w553964 (M := N) (φ.app ι A ⊓ φ.app ι B) = w553964 (A ⊔ B) - w553964 (A ⊓ B)
  rw [← φ.w107827, ← φ.w102243, h, h]

theorem w166532 (h : ∀ A : M.Sub ι, w553964 (M := N) (φ.app ι A) = w553964 A) : Function.Injective (φ.app ι) :=
  fun A B e => w919496.w015167 (L := M.Sub ι) (by rw [← w346664 φ h, e, w919496.w445792])

theorem w315712 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.w710231 _ A

theorem w108536 {ψ : M.tov747052.Hom N.tov747052} {𝒰 : Set (M.Sub Unit)} (hgen : M.w056596 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, w553964 (M := N) (φ.app ι A) = w553964 A) (hψ : ∀ A : M.Sub ι, w553964 (M := N) (ψ.app ι A) = w553964 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine w919496.w015167 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have w881442 := w919496.w654087 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [w346664 φ hφ, φ.w559839 h hB, w346664 ψ hψ, w919496.w640794 B] at w881442
  linarith

variable (h : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A)
theorem w314965 (x y : M.F) : w530770 (w842033 φ h x) (w842033 φ h y) = w530770 x y := w723331 (w483992 φ h) (w608777 φ h) x y
theorem w028751 (x : M.F) : (w842033 φ h x).v463997 = x.v463997 := w560912.w274516 _ _ _ x
theorem w699730 {x y : M.F} : w560912.w880964 (w842033 φ h x) (w842033 φ h y) ↔ w560912.w880964 x y := by
  rw [w560912.w880964, w560912.w880964, ← w127528, ← w608777 φ h, (w483992 φ h).injective.eq_iff]
theorem w391645 {n n' x : M.F} (o : w560912.w880964 n n') (k : w560912.w746031 n n' x) :
    w560912.w746031 (w842033 φ h n) (w842033 φ h n') (w842033 φ h x) := by
  rw [((w699730 φ h).2 o).w584887, w314965, w314965]
  exact (o.w584887 x).1 k

theorem w156381 {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, w842033 φ h x = y := by
  choose s hs using hy
  have inj := w166532 φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.w102243, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have w994276 : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [w230914, h, one_mul, le_refl]
  have w883994 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, w230914, w230914, h]
  have w948958 : w357961.v296260 (M.Sub Unit) = w357961.v296260 (N.Sub Unit) := by
    rw [w357961.v296260, w357961.v296260, w230914, w230914, ← h, φ.w922136]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, w560912.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', w694147.w195941 (L' := N.Sub Unit) mono w994276 dir]
    simp only [hs]
  · rw [w694147.w285800 (L' := N.Sub Unit) mono w994276 anti.directed_le, φ.w922136]
    simp only [hs]
    exact y.top
  · rw [w694147.w195941 (L' := N.Sub Unit) mono w994276 anti.directed_ge, φ.w696044]
    simp only [hs]
    exact y.bot
  · simpa only [w883994] using y.w143785
  · simpa only [w883994, w948958] using y.w394606
end Isometric

section Gen
variable (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem w568828 (A : (M.gen 𝒰).Sub ι) : w553964 (M := M) ((M.w831806 𝒰).app ι A) = w553964 A := rfl
theorem w192982 {A : M.Sub ι} : A ∈ Set.range ((M.w831806 𝒰).app ι) ↔ A ∈ M.w056596 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem w274566 {A : M.Sub ι} (h : v747052.v968609 𝒰 ι A) : A ∈ M.w056596 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [w919496.w445792]⟩

variable {M 𝒰}
theorem w718762 {N : w322504.{u} R} (φ : M.tov747052.Hom N.tov747052) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : v747052.v968609 𝒰 ι B) :
    ∃ A, v747052.v968609 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.w696044⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.w102243 A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.w107827 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.w169061 t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.w884161 t A⟩

theorem w407930 {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.w831806 𝒰).app Unit V = U) :
    (M.gen 𝒰).w056596 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.w192982 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := w718762 (M.w831806 𝒰) h hB
  exact ⟨B', hB', by rwa [w346664 _ (M.w568828 𝒰)] at d⟩
end Gen

end w357961.w322504
