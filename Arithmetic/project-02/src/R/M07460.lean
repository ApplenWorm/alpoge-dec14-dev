import Mathlib
import R.M17303
import R.M07676
import R.M98547
import R.M66304
import R.M97060
import R.M29553
import R.M91027
import R.M53566
import R.M10244
import R.M88987
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w949953 : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), w700544 D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem w653086 : w949953.{u} :=
  fun _ _ hD _ hC => hD.w681368 hC

theorem w393985 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : w378854 I) : w378854 (I.comap f.hom) :=
  w321517.w941068 f I h

private theorem w982780 {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW w536982 w339715
  obtain ⟨a, w808294, w611282⟩ := w536982
  obtain ⟨b, w695256, w994756⟩ := w339715
  obtain ⟨x, w254762, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, w808294.1, w611282, w808294.2⟩ ⟨b, w695256.1, w994756, w695256.2⟩
  exact ⟨x, ⟨w254762, hx1.2⟩, hx1.1, hx2.1⟩

private theorem w795507 {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ w465270 w502098 h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp w465270
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp w502098
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem w674103 {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (w783857 : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (w310719 : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have w714616 : IsIrreducible C := hC.1
  have w132882 : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have w339715 : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, w310719⟩
  have w424672 : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨w339715, w982780 w714616.2 w132882⟩
  have w097592 : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := w424672.image f hf.continuousOn
  obtain ⟨T, hT, w894881⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ w097592
  have w081320 : IsIrreducible T := hT.1
  have w889835 : f x₀ ∈ T := w894881 ⟨x₀, ⟨hx₀, w310719⟩, rfl⟩
  have w901280 : (T ∩ Uc).Nonempty := ⟨f x₀, w889835, w310719⟩
  have w722790 : IsIrreducible (T ∩ Uc) := ⟨w901280, w982780 w081320.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, w310719⟩, w889835, w310719⟩, w795507 (fun y hy => hy.2) w722790.2⟩
  have w833412 : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hgs x hx.2
      refine ⟨y, ?_, hy⟩
      have h3 : f (g y) = (y : β) := hgf y
      rw [hy] at h3
      show (y : β) ∈ T ∩ Uc
      rw [← h3]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show f (g y) ∈ T ∩ Uc
      rw [hgf y]
      exact hy
  have w067496 : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [w833412]
    exact hpre.image g w783857.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨w894881 ⟨x, hx, rfl⟩, hx.2⟩
  have w746262 : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen w714616.2 w132882 w339715
  have w170526 : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 w067496.closure (w746262.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨w170526 hx, hx.2⟩
  have w291659 : T ∩ Uc ⊆ K := by
    intro y hy
    have hx : g ⟨y, hy.2⟩ ∈ C ∩ f ⁻¹' Uc := by
      refine hVW ?_
      show f (g ⟨y, hy.2⟩) ∈ T ∩ Uc
      rw [hgf ⟨y, hy.2⟩]
      exact hy
    have h5 : f (g ⟨y, hy.2⟩) ∈ K := hCK hx.1
    rw [hgf ⟨y, hy.2⟩] at h5
    exact h5
  refine ⟨T, hT, ?_⟩
  have hd : T ⊆ closure (T ∩ Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen w081320.2 hUc w901280
  exact hd.trans (closure_minimal w291659 hK)

private theorem w896437 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem w507281 {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : w718279 π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := w611029 X X' π Z hπ
  have w408285 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have w020317 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
    intro A B f z
    simp
  let e := asIso (π ∣_ Z.support.compl)
  have hmem : ∀ y : ↥(((Z.support : Set ↥X))ᶜ), (y : ↥X) ∈ Z.support.compl := fun y => y.2
  have hcont : Continuous (⇑e.inv.base) := e.inv.continuous
  refine ⟨fun y => (e.inv.base ⟨(y : ↥X), hmem y⟩).1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp
      (hcont.comp (continuous_subtype_val.subtype_mk hmem))
  · intro y
    have h1 : e.hom.base (e.inv.base ⟨(y : ↥X), hmem y⟩) = ⟨(y : ↥X), hmem y⟩ :=
      w408285 _ _ e _
    have h2 := morphismRestrict_base_coe π Z.support.compl (e.inv.base ⟨(y : ↥X), hmem y⟩)
    show ⇑π.base (e.inv.base ⟨(y : ↥X), hmem y⟩).1 = (y : ↥X)
    rw [← h2]
    exact congrArg Subtype.val h1
  · intro x hx
    have hx' : x ∈ π ⁻¹ᵁ Z.support.compl := hx
    refine ⟨⟨⇑π.base x, hx⟩, ?_⟩
    have hb : e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme)
        = ⟨⇑π.base x, hmem ⟨⇑π.base x, hx⟩⟩ :=
      Subtype.ext (morphismRestrict_base_coe π Z.support.compl ⟨x, hx'⟩)
    have hc : e.inv.base (e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme))
        = ⟨x, hx'⟩ := w020317 _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem w887952 (w846563 : w949953.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : w718279 π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (w592256 : (Z.comap π) ^ m * I' = I.comap π)
    (hI : w378854 I) : w378854 I' := by
  rw [w027300] at hI ⊢
  intro C hC hsub
  have w804401 : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : w787969 I' x ≠ ⊤ := (w784718 I' x).mp (hsub hx)
    refine (w784718 (I.comap π) x).mpr ?_
    rw [← w592256, w826513]
    intro hcon
    have hle : w787969 ((Z.comap π) ^ m) x * w787969 I' x ≤ w787969 I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, w086149, w360141⟩ := Set.not_subset.mp (w846563 X' (Z.comap π) hπ.1 C hC)
  have w310719 : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine w360141 ?_
    rw [w896437 π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← w896437 π I]
    exact w804401
  obtain ⟨g, w783857, hgf, hgs⟩ := w507281 π Z hπ
  obtain ⟨T, w274767, hTK⟩ :=
    w674103 (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g w783857 hgf hgs C hC x₀ w086149 w310719
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T w274767 hTK

namespace w570236

theorem w156816 (w846563 : w949953.{u})
    {T : w933046.{u}} (hT : T.v225906) (s : T.v623521) :
    ∀ t : ℕ, t ≤ s.tow129261.length → w378854 (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.w263128]
    exact w393985 s.tow129261.isoZero T.ideal hT.w388907
  | succ n ih =>
    intro hn
    have hlt : n < s.tow129261.length := hn
    refine w887952 w846563 (s.tow129261.w058096 n)
      (s.tow129261.center n) (s.tow129261.w836267 n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : w642662 (s.tow129261.w058096 n) (s.tow129261.center n)
        = (s.tow129261.center n).comap (s.tow129261.w058096 n) := s.w354559 n
    rw [← he]
    exact s.w723795 n hlt

theorem w276155 (w846563 : w949953.{u})
    {T : w933046.{u}} (hT : T.v225906) (s : T.v623521) :
    (w519411.w673309 s).tow389887.w467916 := by
  intro i hi W hW hsub
  have hlt : i < s.tow129261.length := hi
  have hnz := w156816 w846563 hT s i (Nat.le_of_lt hlt)
  rw [w027300] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ w185976 (s.ideal i) T.mult := s.w425098 i hlt hx
  exact (w344998 (s.ideal i) x).mp
    (w178857 (s.ideal i) hT.one_le_mult h2)

end w570236

end w947660

end
