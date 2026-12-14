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
  have hi : Integrable fun a => (ξ.step a).v201174.toReal :=
    w560912.w517048 h.fin (fun S : w775528 Λ M => S.v201174.toReal) (by simp [w470578]) (by simp [w012331])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem v114827.w361703 (h : v114827 ξ) : ξ.w106031 :=
  h.w664774.trans_ne ENNReal.ofReal_ne_top

theorem v114827.w112610 (h : v114827 ξ) : w943908 N z ξ = w560912.w615686 (w416919 N z) ξ := by
  unfold w416919
  rw [w560912.w090572 h.fin (by simp [w253695]) (by simp [w470578]), w560912.w809385 h.fin N fun v => w253695 v (z v),
    w560912.w489648 h.fin (by simp [w470578]) (by simp [w012331]), w943908, w628217.v201174, h.w664774,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem w846945 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) : v114827 (w560912.v777704 x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [w560912.w340612]; split_ifs <;> simp)
  dg a := by rw [w560912.w340612]; split_ifs <;> simp [w012331, w470578, hx]

theorem w026904 {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) : w943908 N z (w560912.v777704 x) = w416919 N z x := by
  rw [(w846945 hx).w112610, w560912.w401945 (w733634 N z)]

theorem w603749 (c : w569116 M) (f : ℕ) : v114827 (c.w034975 Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.w015542 then w775528.gen Λ f b h else ⊥).subset ?_,
    fun a => w969089 f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def w600722 (Λ : w143928 K) (M : w322504.{0} K) : Sublattice (w775528 Λ M) where
  carrier := {x | x.v201174 ≠ ∞}
  supClosed' _ hx _ hy := (w686619 hx hy).1
  infClosed' _ hx _ hy := (w686619 hx hy).2

theorem v114827.box (h : v114827 ξ) (h' : v114827 η) :
    v114827 (ξ ⊞₂ η) ∧ w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := w560912.w357627 (w416919 N z) (w600722 Λ M) (w733634 N z)
    (fun _ ha _ hb => w822458 N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : v114827 (ξ ⊞₂ η) := ⟨w560912.w372661 h.fin h'.fin, mem⟩
  rw [h.w112610, h'.w112610, hb.w112610]
  exact ⟨hb, le⟩

theorem v114827.w954380 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : v114827 ξ) :
    v114827 (ξ.w954380 d) ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := by
  have hb : v114827 (ξ.w954380 d) := ⟨w560912.w989423 _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (w775528.w977251 d _)⟩
  rw [h.w112610, hb.w112610, w628217.w954380, w560912.w833468]
  refine ⟨hb, w560912.w062730 h.fin (w733634 N z) ?_ ?_ fun a => w506174 N z d (h.dg a)⟩
  · rw [w560912.w309117 _ (w775528.w453174 d), w733634]
  · simp only [w775528.w784232, w000824, w322504.w976979.w011751]

theorem w537092 : Continuous fun ξ : w628217 Λ M => ∑ v ∈ N, v748064 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (w225675 (z v)) fun ξ η => by
    linarith [w168996 ξ η v (z v)]).continuous

theorem w411753 {x : ℕ → w628217 Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).w106031) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ w943908 N z (x n)) :
    ξ.w106031 ∧ c ≤ w943908 N z ξ := by
  have w573381 := (((w537092 N z).tendsto ξ).comp hx).sub hc
  have w236842 : ∀ n, (x n).v201174 ≤ ∑ v ∈ N, v748064 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' w573381 fun n => ENNReal.toReal_nonneg.trans (w236842 n)
  have lim : ξ.v593690 ≤ ENNReal.ofReal (∑ v ∈ N, v748064 v (z v) ξ - c) := by
    refine (w396319 ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal w573381).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (w236842 n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def w208090 (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : w569116 M) : ℝ :=
  ∑ v ∈ N, v748064 v (z v) (c.w034975 Λ f) - c.v201174 / Λ.Q f

theorem w067192 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c ≤ w943908 N z (c.w034975 Λ f) :=
  sub_le_sub_left (w569116.w601979 c f).2 _

theorem w082419 (h : ξ.w106031) : ∃ (f : ℕ → ℕ) (c : ℕ → w569116 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).w034975 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (w943908 N z ξ)) ∧
      ∀ n, low n ≤ w208090 Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => w009029 ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((w537092 N z).tendsto ξ).comp hξ).sub_const ξ.v201174).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [w208090]
  linarith [(hc n).2]

theorem w661804 (h : ξ.w106031) (h' : η.w106031) : w106031 (ξ ⊞₂ η) ∧ w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := w082419 N z h
  obtain ⟨f', c', w926000, hc', hl', hle'⟩ := w082419 N z h'
  have key := fun n => (w603749 (Λ := Λ) (c n) (f n)).box N z (w603749 (c' n) (f' n))
  refine w411753 N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => w933315 _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.w361703) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (w067192 N z _ _)) ((hle' n).trans (w067192 N z _ _))).trans (key n).2

theorem w459458 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : ξ.w106031) :
    (ξ.w954380 d).w106031 ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := w082419 N z h
  have key := fun n => (w603749 (Λ := Λ) (c n) (f n)).w954380 N z d
  refine w411753 N _
    (((w560912.w670827 (w775528.w954380 d) (w775528.w453174 d) (w775528.w784232 d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.w361703) hl fun n => (hle n).trans ((w067192 N z _ _).trans (key n).2)

end w398523
end w904492
end w357961
