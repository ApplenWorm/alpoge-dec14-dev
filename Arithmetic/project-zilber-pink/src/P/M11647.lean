import Mathlib
import P.M02216
import P.M21842
import P.M71460
import P.M80857
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w231670

variable {g : ℕ}

private theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  simpa [v886128] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem w115685 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(hL2 g).1, show v886128 ((1 : w467740 g) : v460876 g ℤ) = 1 by simp [v886128]]
  exact ((hL2 g).2.2.1 τ).1

private theorem w893910 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (w217862 γ).1).2 τ hτ).1

private theorem w108821 (hL2 : v972529) (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, w231131]
  exact ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ (w217862 δ).1

private theorem w573010 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (-γ.1) τ = v089970 γ.1 τ := by
  obtain ⟨hq, w217862, h1, hα⟩ := hL2 g
  have hm : (-1 : v460876 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : v886128 (-γ.1) = -1 * v886128 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem w999924 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hl : w816164 g M 𝒯)
    {Γ : Subgroup (w467740 g)} (hΓ : w006465 g M ≤ Γ) {D : Set (w300491 g)} (hD : D ⊆ w499241 g) :
    w059429 Γ (w059429 (w006465 g M) D) = w059429 Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (w108821 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (w115685 hL2 τ).symm⟩, rfl⟩

private theorem w454153 (hL2 : v972529) {M : ℕ} (hst : (w006465 g M).FiniteIndex)
    (hinv : ∀ W, v556251 (w500648 M) W → w059429 (w006465 g M) W = W) (Γ : Subgroup (w467740 g))
    {W : Set (w300491 g)} (hW : v556251 (w500648 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => v089970 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨v089970 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show v089970 s.1 (v089970 (s⁻¹).1 τ) = τ
    rw [← w108821 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, w115685 hL2]
  have := hst
  refine (Set.finite_range fun q : w467740 g ⧸ w006465 g M => (fun τ => v089970 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
  refine ⟨(γ : w467740 g ⧸ w006465 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => w108821 hL2 γ s (hWs hτ)

private theorem w719877 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} (hΓ : w006465 g M ≤ Γ) (S' : Set (w300491 g)) :
    w733592 Γ S' ↔ ∃ S, w733592 (w006465 g M) S ∧ S' = F.v609327 (fun (γ : w467740 g) τ => v089970 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, v232593 𝔥 ⊆ w499241 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, w713276, rfl⟩
    exact ⟨w059429 (w006465 g M) (v232593 𝔥), ⟨𝔥, w713276, rfl⟩, (w999924 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, w713276, rfl⟩, rfl⟩
    exact ⟨𝔥, w713276, w999924 hL2 hl hΓ (hdom 𝔥)⟩

open w299695 w299695.U in
theorem w870516 (x : w299695.w409063) (w550863 : w526792) (w456816 : w784697) (w783067 : w814888) (nm : w902830) (int : w299484) {M M' : ℕ} (l : v080436 g M)
    (l' : v080436 g M') (d : M ∣ M') {W V' : Set (w300491 g)} (hW : Sub M W) (hV : v556251 (w500648 M') V' ∨ V' = W)
    (h : W ⊆ w059429 (w006465 g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ w059429 (w006465 g M) W' = W ∧ w293545 M' W' = w293545 M W ∧
      w309973 M' W' = w309973 M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.w524808 g M _ l.1
  obtain ⟨w747348, -, w583709, -, w462446, w810668, -⟩ := x.w524808 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : w006465 g M' ≤ w006465 g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((w747348 γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := w810138.w231670.w853431 x.w586532 x.w524808 x.w177008 w550863 w456816 w783067 nm g
  have m := x.w505413 g M' _ l'.1
  exact F.w938986 (a := fun (γ : w467740 g) τ => v089970 γ.1 τ) x.w398042 (x.w602140 _ _ _ _ _ m).1
    (fun τ hτ => ⟨w115685 x.w586532 τ, fun γ _ => ⟨w893910 x.w586532 γ hτ, fun δ _ => w108821 x.w586532 δ γ hτ⟩⟩)
    (fun W hW => ⟨w454153 x.w586532 w583709 w810668 _ hW, fun γ _ => w462446 γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.w777933 g M' _ l'.1).2.1 S hS γ) (w719877 x.w586532 l'.1 le)
    (x.w913482 _ _ _ _ _ _ _ _ _ m (x.w137507 g M' _ l'.1 l'.2)).1 hW hV h

open w299695 w299695.U in
theorem _root_.w299695.U.w681056.v376620 (x : w299695.w409063) (w550863 : w526792) (w456816 : w784697) (w783067 : w814888) (nm : w902830) : w784154 :=
  fun int g M _ V l l' d hV => (w870516 x w550863 w456816 w783067 nm int l l' d hV (.inr rfl)
    ((x.w524808 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end w810138.w231670
