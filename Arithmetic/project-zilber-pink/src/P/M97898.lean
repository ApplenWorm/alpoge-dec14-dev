module

public import P.M49428
public import P.M95557
import P.M62246

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w694147.v821677 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)]
    (N : Type u) [w694147 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  w165905 : ∀ a, val (cls a) = w973788 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), v296260 (L i) ≤ C

theorem w694147.w406600 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), v296260 (L i) ≤ C) :
    ∃ (N : Type u) (_ : w694147 N), Nonempty (w694147.v821677 𝒰 L N) := by
  let _ := w433123.w824036.w278972 h
  exact ⟨_, inferInstance, ⟨⟨w433123.w824036.v500975 𝒰 L, w433123.w824036.w172968,
    fun _ => rfl, C, h⟩⟩⟩

theorem w694147.w544664 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)]
    (C : ℝ)
    (h : ∀ i, v296260 (L i) ≤ C) : ∃ (N : Type u) (_ : w694147 N), Nonempty (w694147.v821677 𝒰 L N) :=
  w694147.w406600 𝒰 L C (.of_forall h)

namespace w694147.v821677
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  (U : w694147.v821677 𝒰 L N)

theorem w466224 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.w165905 a ▸ w329950 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (w694147.w919790 _)).trans_le ((w694147.w021539 _).trans hi))

theorem w670453 (a b : ∀ i, L i) :
    Tendsto (fun i => w919496.rel (a i) (b i)) 𝒰 (𝓝 (w919496.rel (U.cls a) (U.cls b))) := by
  simpa only [w919496.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.w466224 a).sub (U.w466224 (a ⊓ b))

theorem w953035 (a b : ∀ i, L i) :
    Tendsto (fun i => w919496.v560712 (a i) (b i)) 𝒰 (𝓝 (w919496.v560712 (U.cls a) (U.cls b))) := by
  simpa only [w919496.v560712, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.w466224 (a ⊔ b)).sub (U.w466224 (a ⊓ b))

theorem w595163 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => w919496.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [w919496.w644840 h] using U.w670453 a b,
    fun h => w919496.w427529 (tendsto_nhds_unique (U.w670453 a b) h).le⟩

theorem w987675 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  w919496.w015167 <| tendsto_nhds_unique (U.w953035 a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, w919496.w445792])

theorem w263658 : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem w971601 : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem w702817 : Tendsto (fun i => v296260 (L i)) 𝒰 (𝓝 (v296260 N)) := by
  simpa [v296260, U.w263658] using U.w466224 ⊤

theorem w364122 {L' : I → Type u} [∀ i, w694147 (L' i)] {N' : Type u} [w694147 N']
    (U' : w694147.v821677 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : w919496.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * w919496.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.w670453 _ _) ((U.w670453 a b).const_mul C)
      (hf.mono fun i hi => by
        unfold w919496.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, w919496.w472769 (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    w919496.w427529 ((key a b).trans (by rw [w919496.w644840 h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, w919496.w759258, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end w694147.v821677

end w357961
