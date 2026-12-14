module

public import P.M44720

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w082983
open w903466 v767560
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem w890947 {N : I → w322504.{0} K} {Ω : w322504.{0} K} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.w675804 h
  rw [← cls, ← cls]
  exact V.w987675 e

structure w415958 (𝒰 : Ultrafilter I) (O : I → v011500 K G) (P : v011500 K G) extends w335341 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem w940063 (𝒰 : Ultrafilter I) (O : I → v011500 K G) : ∃ P, Nonempty (w415958 𝒰 O P) := by
  have one : ∀ i, (O i).M.v296260 = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := w263242 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.w677320 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.v296260 one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem v230108 {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace w415958
variable {O : I → v011500 K G} {P : v011500 K G} (U : w415958 𝒰 O P)

theorem w987675 {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := w890947 U.tow335341 (fun i => (O i).one) e

theorem w091607 {Q : v011500 K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := v230108 (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem w211691 {Q : v011500 K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, w202324 Q.a (O i).a) :
    ∃ D : w202324 Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).w392085 x) →
      v970510 𝒰 y ∧ D.w392085 x = U.lim y := by
  obtain ⟨D, w779923, w392085⟩ := U.tow335341.w209083 (fun i => (O i).one) s hs fun i hi => (d i hi).tow976979
  exact ⟨⟨D, fun g ι _ => U.w091607 (fun i hi => (d i hi).w779923 ι) (D.w779923 ι) (w779923 ι) g
    fun i hi => (d i hi).w163620 g ι⟩, w392085⟩
end w415958

theorem w051523 {M Ω : w322504.{0} K} {N : I → w322504.{0} K} (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tov747052.Hom (N i).tov747052)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := N i) ((φ i hi).app ι S) = w322504.w553964 S) :
    ∃ (Φ : M.tov747052.Hom Ω.tov747052) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := Ω) (Φ.app ι S) = w322504.w553964 S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = w322504.w842033 (φ i hi) (hφ i hi Unit) x) →
        v970510 𝒰 y ∧ w322504.w842033 Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.v134199 h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have w983705 : v970510 𝒰 y := w560912.w307669.w439627 (μ := x.v008408) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, w322504.w186187])
  refine ⟨w983705, w560912.ext (funext fun t => ?_)⟩
  rw [U.w269943 y w983705, w560912.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem w415958.w094383 {O : I → v011500 K G} {P Q : v011500 K G} (U : w415958 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, w024512 Q.a (O i).a) : ∃ J : w024512 Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).w392085 x) →
        v970510 𝒰 y ∧ J.w392085 x = U.lim y := by
  obtain ⟨Φ, w553964, app, w392085⟩ := w051523 U.tow335341 (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).w553964
  exact ⟨⟨Φ, w553964, fun g ι _ => U.w091607 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).w163620 g ι⟩, app, w392085⟩

theorem w050913 {O P : v011500 K G} (U : w415958 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : w024512 O.a (P.a.comp ρ), ∀ x, v970510 𝒰 (N := fun _ => O.M) (fun n => O.a.w392085 (c n) x) ∧
      j.w392085 x = U.lim fun n => O.a.w392085 (c n) x := by
  obtain ⟨Φ, w553964, app, w392085⟩ := w051523 U.tow335341 (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.w553964 (c n)
  refine ⟨⟨Φ, w553964, fun g ι _ A => ?_⟩, fun x => w392085 x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.w987675 ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end w357961.w080701.w082983
