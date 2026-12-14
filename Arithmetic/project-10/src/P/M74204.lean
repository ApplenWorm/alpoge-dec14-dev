module

public import P.M57396

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w398523
open w628217
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : w628217 Λ M}

structure v114827 (ξ : w628217 Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).v201174 ≠ ∞

theorem v114827.w664774 (h : v114827 ξ) : ξ.v593690 = ENNReal.ofReal (∫ a, (ξ.step a).v201174.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (w560912.w517048 h.fin (fun x => x.v201174.toReal) (by simp [w470578]) (by simp [w012331]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), v593690]

theorem v114827.w361703 (h : v114827 ξ) : ξ.w106031 := h.w664774.trans_ne ENNReal.ofReal_ne_top

theorem v114827.w112610 (h : v114827 ξ) : w943908 N z ξ = w560912.w615686 (w416919 N z) ξ := by
  have bot : (w775528.v201174 (⊥ : w775528 Λ M)).toReal = 0 := by simp [w470578]
  have top : (w775528.v201174 (⊤ : w775528 Λ M)).toReal = 0 := by simp [w012331]
  unfold w416919
  rw [w560912.w090572 h.fin (by simp [w253695]) bot, w560912.w809385 h.fin N fun v => w253695 v (z v),
    w560912.w489648 h.fin bot top, w943908, w628217.v201174, h.w664774,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem w846945 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) : v114827 (w560912.v777704 x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [w560912.w340612]; split_ifs <;> simp)
  dg a := by
    rw [w560912.w340612]
    split_ifs <;> simp [w012331, w470578, hx]

theorem w026904 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) : w943908 N z (w560912.v777704 x) = w416919 N z x := by
  rw [(w846945 hx).w112610, w560912.w401945 (w733634 N z)]

theorem w603749 (c : w569116 M) (f : ℕ) : v114827 (c.w034975 Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := w969089 f _ (c.deg a)

def w600722 (Λ : w143928 K) (M : w322504.{0} K) : Sublattice (w775528 Λ M) where
  carrier := {x | x.v201174 ≠ ∞}
  supClosed' _ hx _ hy := (w686619 hx hy).1
  infClosed' _ hx _ hy := (w686619 hx hy).2

theorem v114827.box (h : v114827 ξ) (h' : v114827 η) :
    v114827 (ξ ⊞₂ η) ∧ w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := w560912.w357627 (w416919 N z) (w600722 Λ M) (w733634 N z)
    (fun _ hx _ hy => w822458 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : v114827 (ξ ⊞₂ η) := ⟨w560912.w372661 h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.w112610, h'.w112610, simple.w112610]⟩

theorem v114827.w954380 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : v114827 ξ) :
    v114827 (ξ.w954380 d) ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := by
  have simple : v114827 (ξ.w954380 d) :=
    ⟨w560912.w989423 _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (w775528.w977251 d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.w112610, simple.w112610, w628217.w954380, w560912.w833468]
  refine w560912.w062730 h.fin (w733634 N z) ?_ ?_ fun a => w506174 N z d (h.dg a)
  · rw [w560912.w309117 _ (w775528.w453174 d), w733634]
  · simp only [w775528.w784232, w000824, w322504.w976979.w392085, w560912.w274516]

theorem w537092 : Continuous fun ξ : w628217 Λ M => ∑ v ∈ N, v748064 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (w225675 (z v))
    fun ξ η => sub_le_iff_le_add'.1 (w168996 ξ η v (z v))).continuous

theorem w411753 {x : ℕ → w628217 Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).w106031) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ w943908 N z (x n)) :
    ξ.w106031 ∧ c ≤ w943908 N z ξ := by
  have lim := (((w537092 N z).tendsto ξ).comp hx).sub hc
  have w350803 : ∀ n, (x n).v593690.toReal ≤ ∑ v ∈ N, v748064 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, v748064 v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (w350803 n)
  have bound : ξ.v593690 ≤ ENNReal.ofReal (∑ v ∈ N, v748064 v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.w396319 x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (w350803 n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def w208090 (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : w569116 M) : ℝ :=
  ∑ v ∈ N, v748064 v (z v) (c.w034975 Λ f) - c.v201174 / Λ.Q f

theorem w067192 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c ≤ w943908 N z (c.w034975 Λ f) :=
  sub_le_sub_left (c.w601979 f).2 _

theorem w082419 (h : ξ.w106031) : ∃ (f : ℕ → ℕ) (c : ℕ → w569116 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).w034975 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (w943908 N z ξ)) ∧
      ∀ n, low n ≤ w208090 Λ N z (f n) (c n) := by
  choose f _ c w305471 w375690 using fun n : ℕ => ξ.w009029 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).w034975 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ w305471 n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (w375690 n) _⟩
  simpa only [add_zero, Function.comp_apply, w943908] using (((w537092 N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.v201174)

theorem w661804 (h : ξ.w106031) (h' : η.w106031) : w106031 (ξ ⊞₂ η) ∧ w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, w800715, le⟩ := w082419 N z h
  obtain ⟨f', c', w926000, lim', w130709, le'⟩ := w082419 N z h'
  have box := fun n => (w603749 (Λ := Λ) (c n) (f n)).box N z (w603749 (c' n) (f' n))
  exact w411753 N z ((w327532.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.w361703) (w800715.add w130709) fun n =>
      (add_le_add ((le n).trans (w067192 N z _ _)) ((le' n).trans (w067192 N z _ _))).trans (box n).2

theorem w459458 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : ξ.w106031) :
    (ξ.w954380 d).w106031 ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := by
  obtain ⟨f, c, low, lim, w800715, le⟩ := w082419 N z h
  have w779923 := fun n => (w603749 (Λ := Λ) (c n) (f n)).w954380 N z d
  exact w411753 N _ (((w560912.w670827 _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (w779923 n).1.w361703) w800715 fun n => ((le n).trans (w067192 N z _ _)).trans (w779923 n).2

end w398523
end w904492
end w357961
