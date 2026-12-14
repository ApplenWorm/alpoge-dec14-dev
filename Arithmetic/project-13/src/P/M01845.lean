module

public import P.M45710
import P.M47454
import P.M85829
import P.M60369
import P.M57977

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w023195
open w903466 w142571 w919496

variable {I : Finset v642603} {x x' : w142571 v642603}

theorem w361023 (k : ℕ) : (v665726 : w142571 v642603).pull k = v665726 := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, v665726, F, ht, ite_true]
  · simp only [pull, v665726, F, ht, ite_false, ite_self]
    rfl

theorem w284078 (hx : x.v887503) (k : ℕ) : (x.pull k).v887503 := let ⟨_, h⟩ := hx.1; (w820327 k hx h).1

theorem w443841 (h : x.w892331 I) : w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem w504164 (hx : x.v887503) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (w053655 hx hx (w443841 h)).sqrt
  simpa only [← h.v118927, fun k => (w820327 k hx h).2.v118927.symm, Real.sqrt_sq (w142571.v466085 _)] using lim

theorem w771426 {M : w322504.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |w322504.w553964 (w104239 v U) - w322504.w553964 (w104239 v V)| ≤ ∑ i, v560712 (U i) (V i) := by
  have w755921 : ∀ U V : κ → M.Sub Unit, w322504.w553964 (w104239 v U) - w322504.w553964 (w104239 v V) ≤ ∑ i, v560712 (U i) (V i) :=
    fun U V => (w081155.w665935 v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [w189959]; exact le_add_of_nonneg_right (w858848 _ _))
  exact abs_sub_le_iff.2 ⟨w755921 U V, by simpa only [w640794] using w755921 V U⟩

variable (m : w915910 w656522)

def w406245 (x : w142571 v642603) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem w292587 (hx : x.v887503) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (w406245 m x)) :=
  haveI := w560912.v452909 (L := m.M.Sub Unit)
  (m.w470586 hx).tendsto_limUnder

theorem w990739 : w406245 m v665726 = m.F v665726 :=
  tendsto_nhds_unique (w292587 m w348829.zero) (by simpa only [w361023] using tendsto_const_nhds)

theorem w852404 (hx : x.v887503) (ne : x ≠ v665726) (b : ℝ) : val ((w406245 m x).step b) = w228818 x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.v627964.1 e)
  refine w560912.w222261 (L := m.M.Sub Unit) m.mass (w292587 m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (w295865 pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((w295865 pos c).tendsto.comp
    ((w504164 hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.w818045 w348829 m.w218559 (w284078 hx k) c).symm

structure v090508 (y : ℕ → w142571 w656522) (x : w142571 v642603) : Prop where
  chain : x.v887503
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (w406245 m x))
  zero : x = v665726 → ∀ k, y k = v665726

theorem w313222 (hx : x.v887503) : v090508 m (fun k => x.pull k) x :=
  ⟨hx, w292587 m hx, fun e k => e ▸ w361023 k⟩

variable {m} in
theorem v090508.w953035 {y : ℕ → w142571 w656522} (h : v090508 m y x) (b : ℝ) :
    Tendsto (fun k => v560712 ((m.F (y k)).step b) ((w406245 m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = w142571.v665726
  · simpa only [h.zero e, e, w990739, w445792] using tendsto_const_nhds
  refine w560912.w809860 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [w852404 m h.chain e]
  exact (w295865 (fun n => e (h.chain.1.v627964.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem w038724 {κ : Type} [Finite κ] {x : κ → w142571 v642603} (hx : ∀ i, (x i).v887503)
    {g : Equiv.Perm (v257026 v642603)} (hg : w663204 g) : ∃ h : ℕ → Equiv.Perm (v257026 w656522),
      (∀ k, w663204 (h k)) ∧ ∀ i, v090508 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := w181075 x fun i => (hx i).1
  obtain ⟨h, w876644, lim⟩ := m.w831673 (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => w348829.move (hx i) ⟨I, hI⟩
  refine ⟨h, w876644, fun i => ⟨chain i, (w292587 m (chain i)).congr_dist
    (lim _ (hx i) ((on i).v426630 Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = w142571.v665726 := by
    rw [← (hx i).1.v627964, ← (hx i).1.w381395 ⟨I, hI⟩, (chain i).1.v627964, e]
  rw [this, w361023, w903153]

theorem w748548 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → w142571 v642603}
    {y : κ → ℕ → w142571 w656522} (h : ∀ i, v090508 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => w322504.w553964 (w104239 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (w322504.w553964 (w104239 v fun i => (w406245 m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => w771426 v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).w953035 (a i)

theorem w885701 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 v642603) (a : κ → ℝ)
    (g : Equiv.Perm (v257026 v642603)) (hx : ∀ i, (x i).v887503) (hg : w663204 g) :
    w322504.w553964 (w104239 v fun i => (w406245 m ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (w406245 m (x i)).step (a i)) := by
  obtain ⟨h, w876644, approx⟩ := w038724 m hx hg
  exact tendsto_nhds_unique ((w748548 m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => w284078 (hx i) k) (w876644 k))
    (w748548 m v (fun i => w313222 m (hx i)) a)

theorem w103269 {ι : Type} [Fintype ι] (w : w756613 ℚ ({x : w142571 v642603 // x.v887503} × ℝ) ι) :
    Tendsto (fun k => w322504.w553964 (M := m.M) (w.eval (w647159 w142571.v887503 fun x => m.F (x.pull k)))) atTop
      (𝓝 (w322504.w553964 (M := m.M) (w.eval (w647159 w142571.v887503 (w406245 m))))) := by
  obtain ⟨l, w994276⟩ := w.v251619.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (w318761 (L := m.M.Sub ι) _ _).trans (w994276 _ _ _)) ?_)
  simpa [w647159] using tendsto_list_sum l fun a _ => (w313222 m a.1.2).w953035 a.2

theorem w434491 {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x x' : w142571 N}
    (hc : w882850 I x x') : x.norm ^ 2 = w401833 I x x ∧ x.norm * (w401833 I x x' / x.norm) = w401833 I x x' ∧
      (w401833 I x x' / x.norm) ^ 2 + √(w401833 I x' x' - (w401833 I x x' / x.norm) ^ 2) ^ 2 = w401833 I x' x' := by
  have root : √(w401833 I x x) = x.norm := by rw [← hc.1.v118927, Real.sqrt_sq x.v466085]
  exact root ▸ w503673 (hc.1.v118927 ▸ sq_nonneg _) (hc.2.1.v118927 ▸ sq_nonneg _) (w908984 hc.1 hc.2.1)

theorem w087988 (hx : x.v887503) (hx' : x'.v887503) (hc : w882850 I x x') :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (w401833 I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(w284078 hx k).1.v627964, hx.1.v627964.1 e, w361023]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (w053655 hx hx' hc).div (w504164 hx) e

theorem w370710 : w159699 w142571.v887503 (w406245 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, w560912.w663959 (m.F (x.pull k)) (m.F (x'.pull k)) = w010032 _ _ _ := fun k =>
    have h := w434491 (w817803 k hx hx' hc)
    w560912.w562734 _ _ fun a b => (w697792 _ _ _ a b).trans (m.normal _ _ _ (w284078 hx k)
      (w284078 hx' k) (w817803 k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := w434491 hc
  rw [← w697792, w677051 (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← w322504.w230914, ← w560912.w076839]
  congr 1
  refine w133072 (l := atTop) (fun k => w560912.w663959 (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := w103269 m ((w756613.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [w756613.eval, w647159] at word
    simp only [w560912.w076839]
    exact word
  · have w900703 := w087988 hx hx' hc
    simp only [law]
    exact w256988 (w504164 hx) w900703
      ((w053655 hx' hx' (w443841 hc.2.1)).sub (w900703.pow 2)).sqrt hf bound

theorem w095549 (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.v887503) (hx' : x'.v887503) (on : x.w892331 I)
    (w937026 : x'.w892331 I') (hd : Disjoint I I') : w406245 m (x.add x') = w406245 m x ⊞₂ w406245 m x' := by
  refine tendsto_nhds_unique (w292587 m (w348829.add hx hx' on w937026 hd))
    (((w327532.tendsto _).comp ((w292587 m hx).prodMk_nhds (w292587 m hx'))).congr fun k => ?_)
  rw [w264352]
  exact (m.add _ _ _ _ (w284078 hx k) (w284078 hx' k) (w820327 k hx on).2 (w820327 k hx' w937026).2
    (w305849 k hd k)).symm

theorem w786602 : w313321 w142571.v887503 (w406245 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := w503846 hS
  obtain ⟨w', rfl, w937026⟩ := w503846 hT
  obtain ⟨v, w573381⟩ := w.w398461 w'
  have step : ∀ k {A : Finset v642603} (x : w142571 v642603) (a : ℝ), x.v887503 → x.w892331 A →
      (m.F (x.pull k)).step a ∈ w127576 w142571.v887503 m.F (v642603.v923614 k A) :=
    fun k _ x a hx hA => ⟨_, a, w284078 hx k, (w820327 k hx hA).2, rfl⟩
  have lim := w103269 m v
  rw [w573381 m.M.tov747052] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((w103269 m w).mul (w103269 m w'))
  rw [w573381 m.M.tov747052]
  exact m.prod _ _ (w305849 k hd k) _ _ (on _ _ _ (step k)) (w937026 _ _ _ (step k))

end w357961.w023195
