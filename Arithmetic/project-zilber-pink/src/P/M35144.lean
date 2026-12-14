module
public import P.M85910
public import P.M17602
public import P.M36691
public import P.M92571
public import P.M03533

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace w883580.Field.w234940.w608827
open w357961 w903466 w919496 w694147

variable {Λ : Type*} [w694147 Λ]

theorem w465821 {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : w560912 Λ} (hx : (Set.range x.step).Finite) :
    w560912.w615686 (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, w560912.w615686 (f i) x := by
  have w022392 : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [w925553.w581256 (w925553.w591381 w022392 hx),
    Finset.sum_congr rfl fun i _ => w925553.w581256 (w925553.w591381 (h0 i) hx),
    ← integral_finset_sum s fun i _ => w925553.w591381 (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem w076764 {f g : Λ → ℝ} {x : w560912 Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    w560912.w615686 f x = w560912.w615686 g x := by
  unfold w560912.w615686
  simp only [hs, ht]

theorem w279044 (x : w560912 Λ) : w560912.w615686 (fun S => val S) x = x.v463997 := by
  have h := w560912.w911232 x (w560912.v777704 ⊤)
  simp only [w560912.w229852, inf_top_eq] at h
  rw [← h, w044525, w560912.w259590]

end w883580.Field.w234940.w608827

namespace w883580.Field.w234940
open w357961 w357961.w080701 w903466 w883580.Field w919496 w694147

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w939987 (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    w560912.w615686 f (h.w708684 σ u) = w560912.w615686 (fun T => f (h.w670872 σ Unit T)) u := by
  unfold w560912.w615686 Ext.w708684
  simp only [w560912.w040377, OrderHom.coe_mk, h.w904795 σ]
  rfl

theorem w508371 (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.w670872 σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((w472769 inf_le_left).trans ?_) (w919790 _)
  rw [w322504.w230914, h.w816947, ← w322504.w230914, val_bot]

theorem w230471
    (w254445 : ∀ (I J : Finset v642603), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit S → v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, w322504.w553964 (S ⊓ h.w670872 σ Unit T) = Fintype.card h.D * w322504.w553964 S * w322504.w553964 T)
    (I J : Finset v642603) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.w152852 y) (hu : h.w152852 u)
    (hyI : ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit (y.step a))
    (w556180 : ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, w530770 y (h.w708684 σ u) = Fintype.card h.D * y.v463997 * u.v463997 := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := w658596.w637883 hy.1
  obtain ⟨w277002, w055743⟩ := w658596.w637883 hu.1
  have w439702 : v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have w834774 : v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit ⊤ := w055743 ▸ w556180 w277002
  have hst : ∀ S T, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit S → v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit T →
      ∑ σ, val (h.w670872 σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, w322504.w230914], ← finsum_eq_sum_of_fintype,
      w322504.w230914, w322504.w230914]
    exact w254445 I J hIJ S T hS hT
  have inner : ∀ S, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit S →
      ∑ σ, w560912.w615686 (fun T => val (h.w670872 σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.v463997 := by
    intro S hS
    have key := w608827.w465821 Finset.univ (fun σ T => val (h.w670872 σ Unit T ⊓ S))
      (fun σ => w508371 h σ S) hu.1
    beta_reduce at key
    rw [← key, w608827.w076764 (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (w556180 a)) (hst S ⊤ hS w834774), w560912.w105663, w608827.w279044]
  have hip : ∀ σ S, w530770 (w560912.v777704 S) (h.w708684 σ u) = w560912.w615686 (fun T => val (h.w670872 σ Unit T ⊓ S)) u := by
    intro σ S
    rw [w044525, w560912.w911232, w939987]
    simp only [w560912.w229852]
  have w586492 : ∀ σ, w560912.w615686 (fun T => val (h.w670872 σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [w560912.w615686, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => w560912.w911232 y (h.w708684 σ u)]
  simp_rw [hip]
  have key := w608827.w465821 Finset.univ
    (fun σ S => w560912.w615686 (fun T => val (h.w670872 σ Unit T ⊓ S)) u) w586492 hy.1
  beta_reduce at key
  rw [← key, w608827.w076764 (g := fun S => (Fintype.card h.D * u.v463997) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ w439702]; ring),
    w560912.w105663, w608827.w279044]
  ring

end w883580.Field.w234940
