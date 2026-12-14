import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def w703726 (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def w104775 (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, v556251 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, v556251 X 𝓕 (a γ '' W)

private lemma w893910 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma w674475 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma w903878 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact w893910 h hγ (hW hτ)

private lemma w050796 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => w674475 h hγ (hW hτ)

private lemma w025728 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := w050796 h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma w997941 (h : w703726 a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ v609327 a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma w081381 {W W' : Set A} (hW : W ⊆ W') : v609327 a Γ W ⊆ v609327 a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma w212374 (h : w703726 a Γ X) {W : Set A} (hW : W ⊆ X) : v609327 a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact w893910 h hγ (hW hτ)

private lemma w182079 (h : w703726 a Γ X) {W : Set A} (hW : W ⊆ X) :
    v609327 a Γ (v609327 a Γ W) = v609327 a Γ W := by
  refine subset_antisymm ?_ (w997941 h (w212374 h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma w050791 (h : w703726 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    v609327 a Γ (a γ '' W) = v609327 a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (w893910 h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, w674475 h hγ (hW hτ)]

private lemma w832220 (W : Set A) : v609327 a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma w133520 (Y Z : Set A) : v609327 a Γ (Y ∪ Z) = v609327 a Γ Y ∪ v609327 a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma w284742 : v609327 a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma w253824 {W : Set A} (hW : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma w825818 (hempty : v556251 X 𝓕 ∅)
    (hunion : ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → v556251 X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : w989219 X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (w005232 : ∀ Y ∈ 𝒞, v556251 X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, v556251 X 𝓕 Y) → v556251 X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H w005232).2 hsub
  clear w005232 hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro w005232
    obtain ⟨h1, h2⟩ := ih fun Z w512847 => w005232 Z (mem_insert_of_mem _ w512847)
    have hY := w005232 Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, w512847, w067157⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ w512847, w067157⟩

private lemma w161232 {W W' : Set A} (hW : W ⊆ W') : v043199 X 𝓕 W ⊆ v043199 X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma w206458 {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ v043199 X 𝓕 W) :
    m ∈ v043199 X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma w357232 (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : w989219 X 𝓕 W) : w989219 X 𝓕 (a γ '' W) := by
  have w894875 := w253824 hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY w512847 hsub => ?_⟩
  have w196490 : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := w674475 h hγ (w894875 hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z w512847).2 _ hγ') w196490 with hWY | w067157
  · exact Or.inl ((image_mono hWY).trans (w025728 h hγ (w253824 hY)).subset)
  · exact Or.inr ((image_mono w067157).trans (w025728 h hγ (w253824 w512847)).subset)

private lemma w097637 (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : v043199 X 𝓕 (a γ '' W) ⊆ v043199 X 𝓕 W := by
  rintro n ⟨c, hc, w673740⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have w562137 : ∀ i, c i ⊆ X := fun i => (w673740 i).2.trans (w903878 h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨w357232 h hfin hγ' (w673740 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (w025728 h hγ (w562137 i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := w025728 h hγ (w562137 j)
  · exact (image_mono (w673740 i).2).trans (w050796 h hγ hW).subset

private lemma w382613 (n1 : w966260) (hno : w937705 X 𝓕) (hfin : w104775 a Γ X 𝓕) {W : Set A}
    (hW : v556251 X 𝓕 W) : v556251 X 𝓕 (v609327 a Γ W) := by
  rw [w832220]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma w037154 (n1 : w966260) (hno : w937705 X 𝓕) (hfin : w104775 a Γ X 𝓕)
    {Z W : Set A} (w512847 : w989219 X 𝓕 Z) (hW : v556251 X 𝓕 W) (hZW : Z ⊆ v609327 a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have w005232 : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, v556251 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 w005232).2 Z w512847 (by rwa [← w832220])
  exact ⟨γ, hγ, hY⟩

private lemma w814802 (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X)
    (hfin : w104775 a Γ X 𝓕) {Z : Set A} (w512847 : w989219 X 𝓕 Z) :
    v043199 X 𝓕 (v609327 a Γ Z) = v043199 X 𝓕 Z := by
  refine Subset.antisymm ?_ (w161232 (w997941 h (w253824 w512847.1)))
  rintro n ⟨c, hc, w230147⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    w037154 n1 hno hfin (w230147 (Fin.last n)).1 w512847.1 (w230147 (Fin.last n)).2
  exact w097637 h hfin hγ (w253824 w512847.1)
    ⟨c, hc, fun i => ⟨(w230147 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma w014546 (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X)
    (hfin : w104775 a Γ X 𝓕) {Y Z : Set A} (hY : w989219 X 𝓕 Y) (w512847 : w989219 X 𝓕 Z)
    (w079372 : Y ⊂ Z) : v609327 a Γ Y ⊂ v609327 a Γ Z := by
  refine lt_of_le_of_ne (w081381 w079372.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z w512847 w079372
  have hc : v043199 X 𝓕 Y = v043199 X 𝓕 Z := by
    rw [← w814802 n1 hno h hfin hY, ← w814802 n1 hno h hfin w512847, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma w608304 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W : Set A}
    (hW : w989219 X 𝓕 W) :
    w989219 X 𝓕' (v609327 a Γ W) := by
  have w894875 := w253824 hW.1
  refine ⟨(w754823 _).2 ⟨w382613 n1 hno hfin hW.1, w182079 h w894875⟩,
    hW.2.1.mono (w997941 h w894875), ?_⟩
  intro Y Z hY w512847 hsub
  rw [w754823] at hY w512847
  rcases hW.2.2 Y Z hY.1 w512847.1 ((w997941 h w894875).trans hsub) with hWY | w067157
  · left
    rw [← hY.2]
    exact w081381 hWY
  · right
    rw [← w512847.2]
    exact w081381 w067157

private lemma w338638 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W' : Set A}
    (hW' : w989219 X 𝓕' W') :
    ∃ Y, w989219 X 𝓕 Y ∧ v609327 a Γ Y = W' := by
  obtain ⟨w005232, hst⟩ := (w754823 W').1 hW'.1
  have w684155 : v556251 X 𝓕' ∅ := (w754823 ∅).2 ⟨hno.empty, w284742⟩
  have w394109 : ∀ Y Z, v556251 X 𝓕' Y → v556251 X 𝓕' Z → v556251 X 𝓕' (Y ∪ Z) := fun Y Z hY w512847 => by
    rw [w754823] at hY w512847 ⊢
    exact ⟨hno.union _ _ hY.1 w512847.1, by rw [w133520, hY.2, w512847.2]⟩
  obtain ⟨w219339, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' w005232
  set w037300 := {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W') Y}
  have w031074 : ∀ Y ∈ w037300, w989219 X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (v609327 a Γ '' w037300) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, w364623⟩ := hx
    exact ⟨v609327 a Γ Y, mem_image_of_mem _ hY, w997941 h (w253824 (w031074 Y hY).1.1) w364623⟩
  have w394419 : ∀ Y' ∈ v609327 a Γ '' w037300, v556251 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (w754823 _).2 ⟨w382613 n1 hno hfin (w031074 Y hY).1.1,
      w182079 h (w253824 (w031074 Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, w771968⟩ :=
    w825818 w684155 w394109 hW' (w219339.image _) w394419 hsub
  refine ⟨Y, (w031074 Y hY).1, Subset.antisymm ?_ w771968⟩
  calc v609327 a Γ Y ⊆ v609327 a Γ W' := w081381 (w031074 Y hY).2
    _ = W' := hst

private lemma w005625 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W' V : Set A}
    (hW' : w989219 X 𝓕' W') (hV : v556251 X 𝓕 V)
    (hsub : W' ⊆ v609327 a Γ V) : ∃ W, w989219 X 𝓕 W ∧ W ⊆ V ∧ v609327 a Γ W = W' := by
  obtain ⟨Z, w512847, rfl⟩ := w338638 w754823 n1 hno h hfin hW'
  have w437781 := w253824 w512847.1
  obtain ⟨γ, hγ, w259312⟩ := w037154 n1 hno hfin w512847 hV ((w997941 h w437781).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, w357232 h hfin hγ' w512847, ?_, w050791 h hγ' w437781⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono w259312
    _ = V := w050796 h hγ (w253824 hV)

private lemma w487861 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W' V' : Set A}
    (hW' : w989219 X 𝓕' W')
    (hV' : w989219 X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := w338638 w754823 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := w005625 w754823 n1 hno h hfin hW' hY.1 hWV.subset
  have w713276 : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, w713276⟩)
  unfold dim at hlt ⊢
  rwa [w814802 n1 hno h hfin hW, w814802 n1 hno h hfin hY]

private lemma w221617 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W : Set A}
    (hW : v609327 a Γ W ⊆ W) :
    v043199 X 𝓕' W = v043199 X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, w673740⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      w487861 w754823 n1 hno h hfin (w673740 i).1 (w673740 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, w776505⟩ := w338638 w754823 n1 hno h hfin (w673740 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← w776505, w814802 n1 hno h hfin hY]
    have hYW : Y ⊆ W := (w997941 h (w253824 hY.1)).trans (w776505 ▸ (w673740 _).2)
    refine w206458 (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact w161232 hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, w673740⟩
    exact ⟨fun i => v609327 a Γ (c i),
      fun i j hij => w014546 n1 hno h hfin (w673740 i).1 (w673740 j).1 (hc hij),
      fun i => ⟨w608304 w754823 n1 hno h hfin (w673740 i).1, (w081381 (w673740 i).2).trans hW⟩⟩

private lemma w152397 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {W : Set A}
    (hW : w989219 X 𝓕 W) : dim X 𝓕' (v609327 a Γ W) = dim X 𝓕 W := by
  have w894875 := w253824 hW.1
  unfold dim
  rw [w221617 w754823 n1 hno h hfin (w182079 h w894875).subset,
    w814802 n1 hno h hfin hW]

private lemma w243752 (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (w097637 h hfin hγ hW) ?_
  have := w097637 (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (w903878 h hγ hW)
  rwa [w050796 h hγ hW] at this

private lemma w563542 (w754823 : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W)
    (n1 : w966260) (hno : w937705 X 𝓕) (h : w703726 a Γ X) (hfin : w104775 a Γ X 𝓕)
    {w060384 w203621 : Set A → Prop}
    (w571340 : ∀ S, w060384 S → ∀ γ ∈ Γ, w060384 (a γ '' S))
    (w924425 : ∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = v609327 a Γ S) (hs : w755641 X 𝓕 w060384) {W : Set A}
    (hW : w989219 X 𝓕 W) : w316019 X 𝓕' w203621 (v609327 a Γ W) = w316019 X 𝓕 w060384 W := by
  have w894875 := w253824 hW.1
  have w181343 : {n | ∃ S', w203621 S' ∧ v609327 a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', w488520, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (w924425 S').1 hS'
      have w970961 := hs.1 S hS
      obtain ⟨γ, hγ, w328628⟩ :=
        w037154 n1 hno hfin hW w970961.1 ((w997941 h w894875).trans w488520)
      exact ⟨a γ '' S, w571340 S hS γ hγ, w328628, by
        rw [w243752 h hfin hγ (w253824 w970961.1), w152397 w754823 n1 hno h hfin w970961]⟩
    · rintro ⟨S, hS, w328628, rfl⟩
      exact ⟨v609327 a Γ S, (w924425 _).2 ⟨S, hS, rfl⟩, w081381 w328628,
        w152397 w754823 n1 hno h hfin (hs.1 S hS)⟩
  unfold w316019
  rw [w181343, w152397 w754823 n1 hno h hfin hW]

end w810138.F

theorem w810138.F.w041878 : w810138.F.w966260 → w810138.F.w537396 := by
  intro n1 A G _ a Γ X 𝓕 𝓕' w060384 w203621 hno h hfin w754823 w571340 w924425 hs
  have w684155 : v556251 X 𝓕' ∅ := (w754823 ∅).2 ⟨hno.empty, w284742⟩
  have w394109 : ∀ Y Z, v556251 X 𝓕' Y → v556251 X 𝓕' Z → v556251 X 𝓕' (Y ∪ Z) := fun Y Z hY w512847 => by
    rw [w754823] at hY w512847 ⊢
    exact ⟨hno.union _ _ hY.1 w512847.1, by rw [w133520, hY.2, w512847.2]⟩
  have hX : v043199 X 𝓕' X = v043199 X 𝓕 X :=
    w221617 w754823 n1 hno h hfin (w212374 h subset_rfl)
  refine ⟨⟨w684155, w394109, fun 𝒞 w713276 h𝒞 => hno.wf 𝒞 w713276 fun Y hY => ((w754823 Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => w608304 w754823 n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (w924425 S').1 hS'
      exact w608304 w754823 n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := w338638 w754823 n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, w052208⟩, w464930⟩ := hs.2 Y hY
      refine ⟨v609327 a Γ S, ⟨(w924425 _).2 ⟨S, hS, rfl⟩, w081381 w052208⟩, ?_⟩
      rintro S' ⟨hS', w431967⟩
      obtain ⟨T, hT, rfl⟩ := (w924425 S').1 hS'
      have w018205 : T ⊆ X := w253824 (hs.1 T hT).1
      obtain ⟨γ, hγ, w492727⟩ := w037154 n1 hno hfin hY (hs.1 T hT).1
        ((w997941 h (w253824 hY.1)).trans w431967)
      calc v609327 a Γ S ⊆ v609327 a Γ (a γ '' T) := w081381 (w464930 ⟨w571340 T hT γ hγ, w492727⟩)
        _ = v609327 a Γ T := w050791 h hγ w018205
  · intro w808703 V' hV'
    obtain ⟨V, hV, rfl⟩ := w338638 w754823 n1 hno h hfin hV'
    refine ((w808703 V hV).image (v609327 a Γ)).subset ?_
    rintro W' ⟨hW', w315812, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := w005625 w754823 n1 hno h hfin hW' hV.1 w315812
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (v609327 a Γ U) (w608304 w754823 n1 hno h hfin hU)
      (w014546 n1 hno h hfin hW hU hWU) (w081381 hUV)
    rwa [w563542 w754823 n1 hno h hfin w571340 w924425 hs hW,
      w563542 w754823 n1 hno h hfin w571340 w924425 hs hU] at this
