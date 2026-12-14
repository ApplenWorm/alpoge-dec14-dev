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

structure w694147.v821677 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)] (N : Type u) [w694147 N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  w165905 : ∀ a, val (cls a) = w973788 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), v296260 (L i) ≤ C
theorem w694147.w406600 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), v296260 (L i) ≤ C) :
    ∃ (N : Type u) (_ : w694147 N), Nonempty (w694147.v821677 𝒰 L N) :=
  letI := w433123.w824036.w278972 h
  ⟨w433123.w824036 𝒰 L, this, ⟨⟨w433123.w824036.v500975 𝒰 L, w433123.w824036.w172968, fun _ => rfl, C, h⟩⟩⟩
theorem w694147.w544664 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)] (C : ℝ)
    (h : ∀ i, v296260 (L i) ≤ C) : ∃ (N : Type u) (_ : w694147 N), Nonempty (w694147.v821677 𝒰 L N) :=
  w694147.w406600 𝒰 L C (.of_forall h)
namespace w694147.v821677
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  (U : w694147.v821677 𝒰 L N)
theorem w466224 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.w165905 a ▸ w433123.w114475 hC a
theorem w670453 (a b : ∀ i, L i) :
    Tendsto (fun i => w919496.rel (a i) (b i)) 𝒰 (𝓝 (w919496.rel (U.cls a) (U.cls b))) := by
  rw [w919496.rel, ← InfHomClass.map_inf]
  exact (U.w466224 a).sub (U.w466224 (a ⊓ b))
theorem w953035 (a b : ∀ i, L i) :
    Tendsto (fun i => w919496.v560712 (a i) (b i)) 𝒰 (𝓝 (w919496.v560712 (U.cls a) (U.cls b))) := by
  simpa only [w919496.w189959] using (U.w670453 a b).add (U.w670453 b a)
theorem w595163 {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => w919496.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => w919496.w644840 h ▸ U.w670453 a b,
    fun h => w919496.w427529 (tendsto_nhds_unique (U.w670453 a b) h).le⟩
theorem w987675 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  w919496.w015167 (tendsto_nhds_unique (U.w953035 a b) (w433123.w623087.v425499 h))
theorem w263658 : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem w971601 : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem w702817 : Tendsto (fun i => v296260 (L i)) 𝒰 (𝓝 (v296260 N)) := by
  have h := U.w466224 ⊤
  rwa [U.w263658] at h
theorem w364122 {L' : I → Type u} [∀ i, w694147 (L' i)] {N' : Type u} [w694147 N'] (U' : w694147.v821677 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.w595163.2 (squeeze_zero' (.of_forall fun _ => w919496.w858848 ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.w595163.1 hab).const_mul C))
    exact (sub_le_sub_left (w919496.w472769 (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.w466224 _).sub (U'.w466224 _))
    (((U.w466224 a).sub (U.w466224 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end w694147.v821677

end w357961
