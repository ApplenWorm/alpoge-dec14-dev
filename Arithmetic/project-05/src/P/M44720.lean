module

public import P.M65106
public import P.M74226
import P.M37829
import P.M58294
import P.M07387

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {G : Type} [Group G]
def v970510 {I : Type} (𝒰 : Ultrafilter I) {N : I → w322504.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε
structure w335341 {I : Type} (𝒰 : Ultrafilter I) (N : I → w322504.{0} K) (Ω : w322504.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  w341674 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  w620613 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  w170083 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  w239347 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).v663963 t) = (cls κ S).v663963 t
  w263658 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  w303562 : ∀ ι [Fintype ι] S, w322504.w553964 (cls ι S) = w973788 𝒰 fun i => w322504.w553964 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  w269943 : ∀ x, v970510 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → w322504.{0} K} {M Ω Ω' : w322504.{0} K}
private theorem w833603 {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : v970510 𝒰 x) : v970510 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact w859841.w307669.w990939 (.of_forall fun i => by rw [w903466.zero_smul']; exact w560912.w072133)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [w560912.w936414 ht, w903466.v039638, ← le_div_iff₀' pos]
private theorem v230108 {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem w263242 (𝒰 : Ultrafilter I) (N : I → w322504.{0} K) (h : ∀ i, (N i).v296260 = 1) :
    ∃ Ω, Nonempty (w335341 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := w322504.w544664 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.v500975
    surj _ _ := V.w576980
    w341674 _ _ := V.w341674
    w620613 _ _ := V.w620613
    w170083 := V.w170083
    w239347 := V.w239347
    w263658 _ _ := V.w263658
    w303562 _ _ := V.w303562
    lim := V.v054060
    w269943 _ hx := (V.w521594 Unit).w269943 hx }⟩⟩
namespace w335341
variable (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1)
theorem w971601 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  w694147.w974805 (by simp only [w322504.w230914, U.w303562, w322504.w629957, w644400, le_refl])
private theorem w548356 : ∃ φ : (v747052.v361912 fun i => (N i).tov747052).Hom Ω.tov747052,
    ∀ ι [Fintype ι] S, φ.app ι (v747052.w816899 S) = U.cls ι S := by
  choose π hπ using fun i => v747052.w067320 (N := fun i => (N i).tov747052) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).w107827 A B)).trans (U.w620613 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).w102243 A B)).trans (U.w341674 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).w922136)).trans (U.w263658 ι)
  · exact (congrArg _ (funext fun i => (π i).w696044)).trans (U.w971601 ι)
  · exact (congrArg _ (funext fun i => (π i).w169061 t A)).trans (U.w170083 t _)
  · exact (congrArg _ (funext fun i => (π i).w884161 t A)).trans (U.w239347 t _)
include h in
theorem w675804 : ∃ V : w322504.v821677 𝒰 N Ω, (∀ ι [Fintype ι] S, V.v500975 S = U.cls ι S) ∧
    ∀ x, v970510 𝒰 x → V.v054060 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.w548356
  let V : w322504.v821677 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨v747052.w816899 S, (hφ ι S).trans hS⟩
      w694423 ι _ S A hA := by
        rw [show A = v747052.w816899 S from v747052.Sub.ext fun x => (hA x).trans v747052.w383104.symm, hφ, U.w303562]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => w560912.ext (funext fun t => ?_)⟩
  rw [U.w269943 x hx, (V.w521594 Unit).w269943 hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem v296260 : Ω.v296260 = 1 := by
  obtain ⟨V, -⟩ := U.w675804 h
  exact tendsto_nhds_unique V.w702817 (tendsto_const_nhds.congr fun i => (h i).symm)
theorem w826453 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    Tendsto (fun i => w530770 (x i) (y i)) 𝒰 (𝓝 (w530770 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  rw [← lim x hx, ← lim y hy]
  exact (V.w521594 Unit).w826453 hx hy
theorem w844922 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  rw [← lim x hx, ← lim y hy]
  exact (V.w521594 Unit).w844922 hx hy
theorem w557434 {x} (hx : v970510 𝒰 x) : Tendsto (fun i => (x i).v463997) 𝒰 (𝓝 (U.lim x).v463997) := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  rw [← lim x hx]
  exact (V.w521594 Unit).w557434 hx
theorem w675445 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  obtain ⟨w983705, e⟩ := (V.w521594 Unit).w675445 hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ w983705]
theorem w589713 (t : ℝ≥0) {x} (hx : v970510 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  obtain ⟨w983705, e⟩ := (V.w521594 Unit).w589713 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ w983705]
theorem w161453 (A : ℝ≥0) {x} (hx : v970510 𝒰 x) : U.lim (fun i => (x i).v311397 A) = (U.lim x).v311397 A := by
  obtain ⟨V, -, lim⟩ := U.w675804 h
  rw [← lim x hx, ← lim _ (w859841.w307669.w990939 (.of_forall fun i => w560912.w750666 (x i) A))]
  exact (V.w521594 Unit).w161453 hx A
private theorem w845743 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, v970510 𝒰 (x n)) (n : ℕ) :
    v970510 𝒰 (fun i => w901257 (fun k => x k i) n) ∧
      U.lim (fun i => w901257 (fun k => x k i) n) = w901257 (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [w901257, w918220 _ _ ht]
    refine ⟨w859841.w307669.box (w833603 _ ih.1) (w833603 _ (hx _)), ?_⟩
    rw [U.w675445 h (w833603 _ ih.1) (w833603 _ (hx _)), U.w589713 h _ ih.1, U.w589713 h _ (hx _), ih.2]
theorem w002824 {x : ℕ → ∀ i, (N i).F} (hx : v970510 𝒰 (x 0)) (he : ∀ i, w055719 fun n => x n i)
    (hl : ∀ n i, (x n i).v008408 = (x 0 i).v008408) (w681963 : w055719 fun n => U.lim (x n)) :
    v970510 𝒰 (fun i => v042171 fun n => x n i) ∧ U.lim (fun i => v042171 fun n => x n i) = v042171 fun n => U.lim (x n) := by
  have mean := U.w845743 h fun n => w560912.w307669.w575245 hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.w675804 h
  obtain ⟨B, hB⟩ := (((V.w521594 Unit).w795797 hx).pow 2).isBoundedUnder_le
  have w919816 : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (w901257 (fun k => x k i) n) (v042171 fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).w793226 n).trans ?_)
    gcongr
    linarith [(he i).w367057 0, sq_nonneg (w225675 (v042171 fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have w983705 : v970510 𝒰 fun i => v042171 fun n => x n i := w560912.w307669.v886026 fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (w919816 n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨w983705, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) w681963.v840176⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.w844922 h (mean n).1 w983705) (w919816 n)
theorem w677320 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, w696799 (Γ i) (N i)) :
    ∃ a : w696799 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.w675804 h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.w677320 (G := fun i => Γ i) fun i => ⟨(b i).tow696799, (b i).w553964⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.w576980 S
    rw [hB, hB]
    exact V.w987675 (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.w553964 (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.w987675 ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem w209083 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, w322504.w976979 M (N i)) :
    ∃ D : w322504.w976979 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).w779923 ι S) → D.w779923 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).w392085 x) →
        v970510 𝒰 y ∧ D.w392085 x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.w675804 h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.v500975 S ≤ V.v500975 T := fun e =>
    inf_eq_left.1 ((V.w341674 _ _).symm.trans (V.w987675 (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.v500975 S = V.v500975 T := fun e =>
    V.w987675 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => v230108 s fun i hi => (d i hi).w779923 ι A
  let D : w322504.w976979 M Ω :=
    { w779923 ι _ := ⟨fun A => V.v500975 (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).w779923 ι).mono hAB⟩
      w554937 ι _ A := (V.w303562 _).trans ((w024202 (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).w554937])).trans (w644400 _))
      w572680 ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).w572680 ι)).trans V.w263658
      map_le t A := (V.w170083 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.w239347 t _).le
      w718561 A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).w718561]).trans (V.w894433 _ _) }
  have w779923 : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).w779923 ι S) →
      D.w779923 ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, w779923, fun x y e => ?_⟩
  have w983705 : v970510 𝒰 y := w560912.w307669.w439627 (μ := x.v008408) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, w524952])
  refine ⟨w983705, w560912.ext (funext fun t => ?_)⟩
  rw [U.w269943 y w983705, (D.w392085 x).left]
  exact biInf_congr fun r _ => w779923 Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem v134199 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tov747052.Hom (N i).tov747052)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := N i) ((φ i hi).app ι S) = w322504.w553964 S) :
    ∃ Φ : M.tov747052.Hom Ω.tov747052, ∀ ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := Ω) (Φ.app ι S) = w322504.w553964 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.w675804 h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.v500975 S = V.v500975 T := fun e =>
    V.w987675 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => v230108 (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.v500975 (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, v747052.Hom.w107827]).trans (V.w620613 _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, v747052.Hom.w102243]).trans (V.w341674 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).w922136).trans V.w263658
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).w696044).trans V.w971601
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).w169061]).trans (V.w170083 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).w884161]).trans (V.w239347 t _)
  · exact (V.w303562 _).trans ((w024202 (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (w644400 _))
private theorem w843028 (U' : w335341 𝒰 N' Ω') (d : ∀ i, w322504.w976979 (N i) (N' i)) (D : w322504.w976979 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.w779923 ι (U.cls ι S) = U'.cls ι fun i => (d i).w779923 ι (S i)) {x} (hx : v970510 𝒰 x) :
    D.w392085 (U.lim x) = U'.lim fun i => (d i).w392085 (x i) := by
  obtain ⟨V, cls, lim⟩ := U.w675804 h
  obtain ⟨V', cls', lim'⟩ := U'.w675804 fun i => (w794493 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (w560912.w307669.w575245 hx (.of_forall fun i => w524952 (d i) (x i)))]
  exact V.w843028 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem w895827 (U' : w335341 𝒰 N' Ω') (d : ∀ i, w322504.w976979 (N i) (N' i)) :
    ∃ D : w322504.w976979 Ω Ω', (∀ ι [Fintype ι] S, D.w779923 ι (U.cls ι S) = U'.cls ι fun i => (d i).w779923 ι (S i)) ∧
      ∀ x, v970510 𝒰 x → D.w392085 (U.lim x) = U'.lim fun i => (d i).w392085 (x i) := by
  obtain ⟨V, cls, -⟩ := U.w675804 h
  obtain ⟨V', cls', -⟩ := U'.w675804 fun i => (w794493 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.w209083 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.w843028 h U' d D hD hx⟩
end w335341
theorem v970510.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).v296260 = 1) (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    v970510 𝒰 fun i => x i ⊞₂ y i := w859841.w307669.box hx hy
theorem v970510.const (x : M.F) : v970510 𝒰 (N := fun _ => M) fun _ => x :=
  w560912.w307669.w439627 (.of_forall fun _ => rfl)
theorem v970510.w575245 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : v970510 𝒰 x) (h : ∀ i, (y i).v008408 = (x i).v008408) :
    v970510 𝒰 y := w560912.w307669.w575245 hx (.of_forall h)

structure w322473 (𝒰 : Ultrafilter I) (S T : w456370 K G) extends Ext S T where
  U : w335341 𝒰 (fun _ => S.src.M) T.src.M
  U' : w335341 𝒰 (fun _ => S.tgt.M) T.tgt.M
  w371122 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  w851648 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  w779923 : ∀ ι [Fintype ι] A, T.d.w779923 ι (U.cls ι A) = U'.cls ι fun n => S.d.w779923 ι (A n)
private theorem w029040 {O : v011500 K G} {b : w696799 G Ω} (U : w335341 𝒰 (fun _ => O.M) Ω) (i : w024512 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.w392085 x = U.lim fun _ => x := by
  refine w560912.ext (funext fun t => ?_)
  rw [U.w269943 _ (v970510.const x), (i.w392085 x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem w194831 (𝒰 : Ultrafilter I) (O : v011500 K G) :
    ∃ (P : v011500 K G) (U : w335341 𝒰 (fun _ => O.M) P.M) (i : w024512 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.v296260 = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := w263242 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.w677320 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.v134199 one Set.univ univ_mem (fun _ _ => v747052.Hom.v011996 _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.v296260 one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem w196043 (𝒰 : Ultrafilter I) (S : w456370 K G) : ∃ T, Nonempty (w322473 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := w194831 𝒰 S.src
  obtain ⟨P', U', i', w031293, act'⟩ := w194831 𝒰 S.tgt
  obtain ⟨D, w779923, w392085⟩ := U.w895827 (fun _ => S.src.one) U' fun _ => S.d.tow976979
  have w163620 : ∀ g ι [Fintype ι] A, D.w779923 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.w779923 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', w779923, S.d.w163620]
  refine ⟨⟨P, P', ⟨D, w163620⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, w031293, act, act', w779923⟩⟩⟩
  rw [w029040 U i diag, w029040 U' i' w031293]
  exact w392085 _ (v970510.const x)
namespace w322473
variable {S T : w456370 K G} (E : w322473 𝒰 S T)
theorem w555642 (x) : E.i.w392085 x = E.U.lim fun _ => x := w029040 E.U E.i E.w371122 x
theorem w153684 (x) : E.i'.w392085 x = E.U'.lim fun _ => x := w029040 E.U' E.i' E.w851648 x
theorem w820520 (g) {x} (hx : v970510 𝒰 x) : T.src.a.w392085 g (E.U.lim x) = E.U.lim fun n => S.src.a.w392085 g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.w675804 fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.w392085 g (x n)) (hx.w575245 fun n => w322504.w186187 _ _ (x n))]
  exact V.w820520 (b := ⟨T.src.a.tow696799, T.src.a.w553964⟩) (fun _ => S.src.a.w553964 g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem w370537 {x} (hx : v970510 𝒰 x) : T.d.w392085 (E.U.lim x) = E.U'.lim fun n => S.d.w392085 (x n) :=
  E.U.w843028 (fun _ => S.src.one) E.U' (fun _ => S.d.tow976979) T.d.tow976979 E.w779923 hx
end w322473

end w357961.w080701
