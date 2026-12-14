import P.M66415
import P.M51814
import P.M31508
import P.M03206

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.Core
open w544227 w100895 w528820

theorem w473688 : w792442 := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have w424751 : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have w332445 : ∀ j (h : i ≤ j) g y, A.v791119 h (e j g y) = e i g (A.v791119 h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have w061511 : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.v752461 i := Quotient.mk'' a with w287964
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have w165002 : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have w549770 : F.Finite := Set.finite_of_encard_eq_coe w165002
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (w549770.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [w287964, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have w729437 : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, w424751]
  have w102701 : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [w238989 S _ (w729437 k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [w424751]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have w005232 : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    w037406 hU.1 w061511 z
  have w259131 : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' w315725
    have h1 : e i (g k) y ∈ k.1 := w102701 k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [w315725, ← w102701 k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have w439749 : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := w991624 hU w061511 hw hz
    have w726112 : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ w726112⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ w726112⟩) '' connectedComponentIn S z := by
      rw [w102701]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le w549770
      _ = (A.N i).index := by rw [Set.ncard_def, w165002]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, w166840.α, hpI, w424751]
    have w573381 := w429217 (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (w872012 (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI w729437 h0 w005232 w259131 w439749 _ (hinv s ε)).2
    exact w573381.symm.le
  · have hcomp : A.proj i ∘ A.v791119 h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have w030394 : Continuous (A.v791119 h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.v791119 h) =
        w166840.mk (A.v791119 h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show w166840.mk _ ((U.p ∘ A.proj i) ∘ A.v791119 h) U.Δ = w166840.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have w943276 : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [w424751]
    have w540447 : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [w424751]
    have w938533 : A.v791119 h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have w339308 : IsClopen ((↑) ⁻¹' (A.v791119 h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have w924582 : ∀ y : (U.pull (A.proj j)).Ω, A.v791119 h y.1 ∈ S := fun y => by
        show A.proj i (A.v791119 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      w005232.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.v791119 h y, w924582 y⟩ : S))
        (Continuous.subtype_mk (w030394.comp continuous_subtype_val) w924582)
    have w407011 : ∀ (k k' : 𝒞) y y', y ∈ A.v791119 h ⁻¹' connectedComponentIn S z →
        y' ∈ A.v791119 h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' w315725
      refine w259131 k k' _ _ hy hy' ?_
      rw [← w332445, ← w332445, w315725]
    have w934804 : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.v791119 h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.v791119 h y ∈ S := by
        show A.proj i (A.v791119 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := w439749 _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.v791119 h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← w332445, Homeomorph.apply_symm_apply, hk]
      show A.v791119 h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (w872012 (U.pull (A.proj j)) (A.v791119 h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) w943276 w540447 w938533 w339308 w407011 w934804 (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, w424751]).1
    rw [hreg, this]
    exact le_rfl

end w439130.w705092.Core
