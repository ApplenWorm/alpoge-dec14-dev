import P.M76406
import P.M25579
import P.M05710

set_option autoImplicit false
noncomputable section
namespace w581521.Z.v921748
open Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H w581521.Z.v080436
open w810138.F (v343061)
open w581521.v783488 (w122178)
variable {s : ℕ} {w : w779472 s}

lemma w205055 {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), w328365 η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma w213369 {ι : Type} {f : ι → w779472 s → ℂ} {u : ι → ℝ} {r : ℝ} (w575353 : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  w174642.w247140.w124559 w575353 (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => w174642.w247140.v532100 (d i) hx j) isOpen_ball fun i _ ht => b i _ (w174642.w247140.w215508 hx ht)
lemma w727048 {κ : Type} [Fintype κ] {β : w779472 s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, v579169 (w739279 s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖w080424 (w739279 s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (w247579 analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : w063846} {M M' : ℕ} {γ δ : w473129 D.n} {x p : w295602 D.n ℝ}
lemma w912113 (h : M' ∣ M) (g : γ ∈ D.w499190 M) : γ ∈ D.w499190 M' := w784756 g fun i j => (Int.natCast_dvd_natCast.2 h).trans (w751940 g i j)
lemma v440542 {a : w473129 D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.w499190 M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.w499190 M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.w499190 M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.w499190 (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (w751940 g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.w499190 (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have w694113 : ∑' γ : D.w499190 (M' * (B + 1)), (D.w499190 M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (w912113 (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans w694113), norm_neg] at this
  exact this.false

variable (c : w122178 D) {z z' : w779472 s → w779472 c.N}
def w678249 (γ : w473129 D.n) (z : w779472 s → w779472 c.N) (w : w779472 s) : w779472 c.N := c.cd (v089970 γ (c.pt (z w)))
open Classical in
def w780666 (W : Set (w295602 D.n ℝ)) (F : (w779472 s → w779472 c.N) → w779472 s → ℂ) (z : w779472 s → w779472 c.N) (w : w779472 s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma w929834 {v : w779472 c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma w533329 (g : γ ∈ D.w499190 M) (h : z w ∈ c.Ω) : w678249 c γ z w ∈ c.Ω ∧ c.pt (w678249 c γ z w) = v089970 γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (w308752 g (w929834 h))).1, (c.bij.2 _ (w308752 g (w929834 h))).2.1⟩
lemma w073334 (g : γ ∈ D.w499190 M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (w678249 c γ z) w :=
  (c.w499379 γ (w856118.v905798 g) _ h).comp a
lemma v584265 (w620623 : w496632) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (w654583 : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, v343061 θ c₀ (c.pt (z' w')) = v343061 θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := w620623 D M κ θ 𝒯 M0 w654583 b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' w456038 w475049 w303567
  rw [← w303567, w456038, w475049]
variable {W : Set (w295602 D.n ℝ)} {F : (w779472 s → w779472 c.N) → w779472 s → ℂ}
lemma w308007 (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : w780666 c W F z w = w780666 c W F z' w := by
  rw [w780666, w780666, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma w274876 (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.w499190 M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] w678249 c δ z) : ∑' γ : D.w499190 M, w780666 c W F (w678249 c γ z') w = ∑' γ : D.w499190 M, w780666 c W F (w678249 c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.w499190 M)).tsum_eq fun γ => w780666 c W F (w678249 c γ z) w]
  refine tsum_congr fun γ => w308007 hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (w533329 g k.1).2, ← w964983.P.w963817]; rfl
lemma w718126 {U : w508236 D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (w780666 c (D.v460018 U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.v460018 U p
  · obtain ⟨w₁, w456038, w475049⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.v460018 U p := fun w' hw => ⟨w929834 (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.w464246.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected w456038
          (w475049.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.v410370} {a : ℕ} {𝒜 : Fin a → w427199 D.n ℚ} {c₀ : Fin (C.r M)} {β : w779472 s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def w925012 (w : w779472 s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ v066965 C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma w728636 {α : w427199 D.n ℚ} (h : D.v463352 D α) (g : δ ∈ D.w499190 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    v343061 (C.θ 3) i (v481252 D (w430843 δ * α) x) j = v343061 (C.θ 3) i (v481252 D α x) j := by
  rw [w873907, w442933]
  exact w772619 (w031811 (w462446 C) g (w430380 h m)) i j
variable (L : w816164 M 𝒜)
include L
lemma v576272 (C : D.v410370) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (v395425 L)).1
lemma v939934 (i : Fin a) : D.v463352 D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma w960607 (g : γ ∈ D.w499190 M) (m : x ∈ D.X) : v066965 C M 𝒜 c₀ (v089970 γ x) = v066965 C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact w772619 (w031811 (v576272 L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← w442933]
  exact (congrArg (v343061 (C.θ 3) j · j') ((w873907 _ _ x).symm.trans (congrArg (v481252 D · x) e))).trans (w728636 (v939934 L i) d m j j')
lemma w925012.v481252 (h : w925012 c z 𝒜 c₀ β w) (g : γ ∈ D.w499190 M) : w925012 c (w678249 c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(w533329 g k.2.1).2, w960607 L g (w929834 k.2.1)]
  exact ⟨w073334 g k.2.1 k.1, (w533329 g k.2.1).1, (w854379 (w031811 (v576272 L C) g (w929834 k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma w925012.v584265 (w620623 : w496632) (h : w925012 c z 𝒜 c₀ β w) (h' : w925012 c z' 𝒜 c₀ β w) : ∃ γ ∈ D.w499190 M, z' =ᶠ[𝓝 w] w678249 c γ z := by
  obtain ⟨a1, a2, a3, w560602⟩ := h.self_of_nhds
  obtain ⟨w747348, w583709, w462446, w810668⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((v576272 L C).sep _ (w929834 a2) _ (w929834 w583709)).1 (w416847 a3 w462446 fun j => congrFun (w810668.trans w560602.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.v481252 L g).self_of_nhds
  exact ⟨γ, g, v921748.v584265 w620623 L.1 (v395425 L) (v576272 L C) d1 w747348 d2 d3 ((c.bij.1 _ w583709).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.v481252 L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (w620623 : w496632) (w499190 : w681056) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : w380327 (v066965 C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : v066965 C M 𝒜 c₀ x = β w) :
    ∃ z, w925012 c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, w456038, w475049, w303567⟩ := w620623 D M _ _ _ L.1 (v395425 L) (v576272 L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = v343061 (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := w456038.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ w475049.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ w303567 :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' w747348 w583709 w462446 w810668 w623347
  obtain ⟨x', m', n', e⟩ := (w499190 D C M a 𝒜 c₀ L p hp p0).1 _ w462446.1 ⟨T, hT, w623347⟩
  have r := (w810668 ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have w570428 : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((v576272 L C).sep _ m' _ (w929834 w583709)).1 (w416847 n' w570428 (congrFun r))
  exact ⟨w747348, w583709, w570428, ((congrArg _ e2).trans (w960607 L g m')).trans e⟩

end w581521.Z.v921748
