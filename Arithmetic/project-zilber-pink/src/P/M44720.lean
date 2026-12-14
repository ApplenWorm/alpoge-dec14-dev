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
  w170083 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  w239347 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).v663963 t) = (cls κ S).v663963 t
  w263658 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  w303562 : ∀ ι [Fintype ι] S, w322504.w553964 (cls ι S) = w973788 𝒰 fun i => w322504.w553964 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  w269943 : ∀ x, v970510 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → w322504.{0} K} {M Ω Ω' : w322504.{0} K}
private theorem v230108 {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem w263242 (𝒰 : Ultrafilter I) (N : I → w322504.{0} K) (h : ∀ i, (N i).v296260 = 1) :
    ∃ Ω, Nonempty (w335341 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := w322504.w544664 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.v500975, fun ι _ => V.w576980, fun ι _ => V.w341674,
    fun ι _ => V.w620613, V.w170083, V.w239347, fun ι _ => V.w263658, fun ι _ => V.w303562, V.v054060,
    fun _ hx => (V.w521594 Unit).w269943 hx⟩⟩⟩
namespace w335341
variable (U : w335341 𝒰 N Ω) (h : ∀ i, (N i).v296260 = 1)
theorem w971601 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.w170083 (0 : Matrix ι ι K) fun _ => ⊤
private theorem w548356 : ∃ φ : (v747052.v361912 fun i => (N i).tov747052).Hom Ω.tov747052,
    ∀ ι [Fintype ι] S, φ.app ι (v747052.w816899 S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (v747052.w596042 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (v747052.w156707 S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    try obtain ⟨T, rfl⟩ := v747052.w789351.2 B
  · simp only [← v747052.w543126, v747052.w156707]; exact U.w620613 ι S T
  · simp only [← v747052.w591502, v747052.w156707]; exact U.w341674 ι S T
  · simp only [← v747052.w302303, v747052.w156707]; exact U.w263658 ι
  · simp only [← v747052.w326077, v747052.w156707]; exact U.w971601 ι
  · show U.cls _ (v747052.w596042 _) = (U.cls _ (v747052.w596042 _)).map t
    simpa only [← v747052.w466645, v747052.w156707] using U.w170083 t S
  · show U.cls _ (v747052.w596042 _) = (U.cls _ (v747052.w596042 _)).v663963 t
    simpa only [← v747052.w797968, v747052.w156707] using U.w239347 t S
include h in
theorem w675804 : ∃ V : w322504.v821677 𝒰 N Ω, (∀ ι [Fintype ι] S, V.v500975 S = U.cls ι S) ∧
    ∀ x, v970510 𝒰 x → V.v054060 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.w548356
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = v747052.w816899 S := v747052.Sub.ext fun x => (hA x).trans v747052.w383104.symm
    rw [hφ]; exact U.w303562 ι S
  · refine w560912.ext (funext fun t => ?_)
    rw [w694147.v821677.w269943 _ hx, U.w269943 x hx]
    simp only [w322504.v821677.w900735, w322504.v821677.v500975, hφ]
include U h
theorem v296260 : Ω.v296260 = 1 :=
  let ⟨V, _⟩ := U.w675804 h
  tendsto_nhds_unique V.w702817 (by simp only [h]; exact tendsto_const_nhds)
theorem w826453 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    Tendsto (fun i => w530770 (x i) (y i)) 𝒰 (𝓝 (w530770 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  rw [← hV x hx, ← hV y hy]; exact w694147.v821677.w826453 _ hx hy
theorem w844922 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  rw [← hV x hx, ← hV y hy]; exact w694147.v821677.w844922 _ hx hy
theorem w557434 {x} (hx : v970510 𝒰 x) : Tendsto (fun i => (x i).v463997) 𝒰 (𝓝 (U.lim x).v463997) := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  rw [← hV x hx]; exact w694147.v821677.w557434 _ hx
theorem w675445 {x y} (hx : v970510 𝒰 x) (hy : v970510 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  obtain ⟨hb, e⟩ := (V.w521594 Unit).w675445 hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem w589713 (t : ℝ≥0) {x} (hx : v970510 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  obtain ⟨hs, e⟩ := (V.w521594 Unit).w589713 hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem w161453 (A : ℝ≥0) {x} (hx : v970510 𝒰 x) :
    U.lim (fun i => (x i).v311397 A) = (U.lim x).v311397 A := by
  obtain ⟨V, -, hV⟩ := U.w675804 h
  have hc : v970510 𝒰 fun i => (x i).v311397 A :=
    w859841.w307669.w990939 (.of_forall fun i => w560912.w750666 _ A)
  rw [← hV x hx, ← hV _ hc]; exact w694147.v821677.w161453 _ hx A
private theorem w845743 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, v970510 𝒰 (x n)) (n : ℕ) :
    v970510 𝒰 (fun i => w901257 (fun k => x k i) n) ∧
      U.lim (fun i => w901257 (fun k => x k i) n) = w901257 (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.w675804 h
  have w684822 (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : v970510 𝒰 y) : v970510 𝒰 fun i => c • y i :=
    ((V.w521594 Unit).w589713 hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [w901257, w918220 _ _ ht]
    have ha := w684822 (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := w684822 (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.w521594 Unit).w675445 ha hb).1, ?_⟩
    rw [U.w675445 h ha hb, U.w589713 h _ ih.1, U.w589713 h _ (hx _), ih.2]
theorem w002824 {x : ℕ → ∀ i, (N i).F} (hx : v970510 𝒰 (x 0)) (he : ∀ i, w055719 fun n => x n i)
    (hl : ∀ n i, (x n i).v008408 = (x 0 i).v008408) (w681963 : w055719 fun n => U.lim (x n)) :
    v970510 𝒰 (fun i => v042171 fun n => x n i) ∧
      U.lim (fun i => v042171 fun n => x n i) = v042171 fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.w675804 h
  have hxn n : v970510 𝒰 (x n) := w560912.w307669.w575245 hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), w225675 (x 0 i) ^ 2 < B :=
    ⟨_, (((V.w521594 Unit).w795797 hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have w305471 n : ∀ᶠ i in (𝒰 : Filter I),
      dist (v042171 fun k => x k i) (w901257 (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).w793226 n).trans ?_))
    gcongr
    exact (((he i).w367057 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : v970510 𝒰 fun i => v042171 fun k => x k i := w560912.w307669.v886026 fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.w845743 h hxn n).1, (w305471 n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) w681963.v840176⟩
  rw [← (U.w845743 h hxn n).2, dist_comm]
  exact le_of_tendsto (U.w844922 h hT (U.w845743 h hxn n).1) (w305471 n)
theorem w677320 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, w696799 (Γ i) (N i)) :
    ∃ a : w696799 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.w675804 h
  obtain ⟨B, hB⟩ := V.w677320 fun i => (⟨(b i).tow696799, (b i).w553964⟩ : w322504.w696799 (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.w553964 (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.w576980 A
    simp only [hB]
    exact V.w987675 (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.v500975 T = (B.hom (π g)).app ι (V.v500975 S); rw [hB]
    exact V.w987675 ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem w209083 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, w322504.w976979 M (N i)) :
    ∃ D : w322504.w976979 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).w779923 ι S) → D.w779923 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).w392085 x) →
        v970510 𝒰 y ∧ D.w392085 x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.w675804 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    v230108 s fun i hi => (d i hi).w779923 ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.v500975 X = V.v500975 Y := fun e => V.w987675 (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.v500975 X ≤ V.v500975 Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.w566827 inf_le_right)
  let D : w322504.w976979 M Ω := ⟨fun ι _ => ⟨fun A => V.v500975 (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).w779923 ι).mono e⟩,
    fun ι _ A => by
      show w322504.w553964 (V.v500975 _) = _
      rw [V.w303562, w024202 (g := fun _ => w322504.w553964 A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg w322504.w553964 (hF _ _ _ _ hi)).trans ((d i hi).w554937 ι A) :)), w644400],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).w572680 ι).trans V.w263658,
    fun t A => by
      show (V.v500975 _).map t ≤ V.v500975 _
      rw [← V.w170083]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.v500975 _ ≤ (V.v500975 _).v663963 t
      rw [← V.w239347]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.v500975 _ = (V.v500975 _).w530411 (V.v500975 _)
      rw [← V.w894433]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).w718561]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : v970510 𝒰 y := w560912.w307669.w439627 (μ := x.v008408)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ w524952 _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine w560912.ext (funext fun a => ?_)
  rw [w694147.v821677.w269943 _ ht, (D.w392085 x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem v134199 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tov747052.Hom (N i).tov747052)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := N i) ((φ i hi).app ι S) = w322504.w553964 S) :
    ∃ Φ : M.tov747052.Hom Ω.tov747052, ∀ ι [Fintype ι] (S : M.Sub ι),
      w322504.w553964 (M := Ω) (Φ.app ι S) = w322504.w553964 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.w675804 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    v230108 s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.w987675 (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.w620613 ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.w341674 ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.w263658 ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.w971601 ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).w169061 t A).trans (U.w170083 t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).w884161 t A).trans (U.w239347 t _)⟩,
    fun ι _ S => ⟨(U.w303562 ι _).trans ((w024202 (g := fun _ => w322504.w553964 S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg w322504.w553964 (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (w644400 _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem w843028 (U' : w335341 𝒰 N' Ω') (d : ∀ i, w322504.w976979 (N i) (N' i)) (D : w322504.w976979 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.w779923 ι (U.cls ι S) = U'.cls ι fun i => (d i).w779923 ι (S i))
    {x} (hx : v970510 𝒰 x) :
    D.w392085 (U.lim x) = U'.lim fun i => (d i).w392085 (x i) := by
  obtain ⟨V, hV, hl⟩ := U.w675804 h
  obtain ⟨V', hV', hl'⟩ := U'.w675804 fun i => (w794493 (d i)).trans (h i)
  have hy : v970510 𝒰 fun i => (d i).w392085 (x i) := w560912.w307669.w575245 hx (.of_forall fun i => w524952 _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.w843028 V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem w895827 (U' : w335341 𝒰 N' Ω') (d : ∀ i, w322504.w976979 (N i) (N' i)) :
    ∃ D : w322504.w976979 Ω Ω',
      (∀ ι [Fintype ι] S, D.w779923 ι (U.cls ι S) = U'.cls ι fun i => (d i).w779923 ι (S i)) ∧
      ∀ x, v970510 𝒰 x → D.w392085 (U.lim x) = U'.lim fun i => (d i).w392085 (x i) := by
  obtain ⟨V, hV, -⟩ := U.w675804 h
  obtain ⟨V', hV', -⟩ := U'.w675804 fun i => (w794493 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.w209083 V' d
  have hD' : ∀ ι [Fintype ι] S, D.w779923 ι (U.cls ι S) = U'.cls ι fun i => (d i).w779923 ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.w843028 h U' d D hD' hx⟩
end w335341
theorem v970510.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).v296260 = 1) (hx : v970510 𝒰 x)
    (hy : v970510 𝒰 y) :
    v970510 𝒰 fun i => x i ⊞₂ y i := w859841.w307669.box hx hy
theorem v970510.const (x : M.F) : v970510 𝒰 (N := fun _ => M) fun _ => x :=
  w560912.w307669.w439627 (.of_forall fun _ => rfl)
theorem v970510.w575245 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : v970510 𝒰 x)
    (h : ∀ i, (y i).v008408 = (x i).v008408) :
    v970510 𝒰 y := w560912.w307669.w575245 hx (.of_forall h)

structure w322473 (𝒰 : Ultrafilter I) (S T : w456370 K G) extends Ext S T where
  U : w335341 𝒰 (fun _ => S.src.M) T.src.M
  U' : w335341 𝒰 (fun _ => S.tgt.M) T.tgt.M
  w371122 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  w851648 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  w779923 : ∀ ι [Fintype ι] A, T.d.w779923 ι (U.cls ι A) = U'.cls ι fun n => S.d.w779923 ι (A n)
private theorem w029040 {O : v011500 K G} {b : w696799 G Ω} (U : w335341 𝒰 (fun _ => O.M) Ω) (i : w024512 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.w392085 x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.w675804 fun _ => O.one
  refine .trans ?_ ((V.w768032 (fun _ => (w024512.v419109 O.a).w954380.tow976979) x).trans
    (hl _ (.const x)))
  exact w560912.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem w194831 (𝒰 : Ultrafilter I) (O : v011500 K G) :
    ∃ (P : v011500 K G) (U : w335341 𝒰 (fun _ => O.M) P.M) (i : w024512 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := w263242 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.w677320 (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.v134199 (fun _ => O.one) Set.univ univ_mem (fun _ _ => (w024512.v419109 O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.v296260 fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem w196043 (𝒰 : Ultrafilter I) (S : w456370 K G) : ∃ T, Nonempty (w322473 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := w194831 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := w194831 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.w895827 (fun _ => S.src.one) U' fun _ => S.d.tow976979
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.w163620 g ι (B n))
  · rw [w029040 U i hi, w029040 U' i' hi']
    exact hl _ (.const x)
namespace w322473
variable {S T : w456370 K G} (E : w322473 𝒰 S T)
theorem w555642 (x) : E.i.w392085 x = E.U.lim fun _ => x :=
  w029040 E.U E.i E.w371122 x
theorem w153684 (x) : E.i'.w392085 x = E.U'.lim fun _ => x :=
  w029040 E.U' E.i' E.w851648 x
theorem w820520 (g) {x} (hx : v970510 𝒰 x) :
    T.src.a.w392085 g (E.U.lim x) = E.U.lim fun n => S.src.a.w392085 g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.w675804 fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.w392085 g (x n)) (hx.w575245 fun n => w322504.w186187 _ _ (x n))]
  exact V.w820520 (b := ⟨T.src.a.tow696799, T.src.a.w553964⟩) (fun _ => S.src.a.w553964 g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem w370537 {x} (hx : v970510 𝒰 x) : T.d.w392085 (E.U.lim x) = E.U'.lim fun n => S.d.w392085 (x n) :=
  E.U.w843028 (fun _ => S.src.one) E.U' (fun _ => S.d.tow976979) T.d.tow976979 E.w779923 hx
end w322473

end w357961.w080701
