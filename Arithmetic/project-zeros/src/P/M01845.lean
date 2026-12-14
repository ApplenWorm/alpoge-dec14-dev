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
  simp only [w142571.pull, w142571.v665726, w142571.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem w284078 (hx : x.v887503) (k : ℕ) : (x.pull k).v887503 :=
  (w820327 k hx hx.1.choose_spec).1

private theorem w790118 {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {y : w142571 N}
    (h : y.w892331 I) : w882850 I y y := by
  simpa only [h.v038501] using (h.w628933 le_rfl le_rfl).1

theorem w443841 (h : x.w892331 I) : w882850 I x x := w790118 h

theorem w504164 (hx : x.v887503) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (w053655 hx hx (w443841 hI)).sqrt
  rw [← hI.v118927, Real.sqrt_sq (w142571.v466085 x)] at lim
  refine lim.congr fun k => ?_
  rw [← (w820327 k hx hI).2.v118927, Real.sqrt_sq (w142571.v466085 _)]

theorem w771426 {M : w322504.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |w322504.w553964 (w104239 v U) - w322504.w553964 (w104239 v V)| ≤ ∑ i,
        v560712 (U i) (V i) := by
  have h1 := w081155.w665935 v U V
  have h2 := w081155.w665935 v V U
  have s : ∑ i, v560712 (U i) (V i) = ∑ i, w919496.rel (U i) (V i) + ∑ i, w919496.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => w189959 _ _
  have n1 : 0 ≤ ∑ i, w919496.rel (U i) (V i) := Finset.sum_nonneg fun i _ => w858848 _ _
  have w570428 : 0 ≤ ∑ i, w919496.rel (V i) (U i) := Finset.sum_nonneg fun i _ => w858848 _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : w915910 w656522)

def w406245 (x : w142571 v642603) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem w292587 (hx : x.v887503) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (w406245 m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.w470586 hx))

theorem w990739 : w406245 m v665726 = m.F v665726 := by
  simp only [w406245, w361023]
  exact tendsto_const_nhds.limUnder_eq

private theorem w897303 {y : w142571 w656522} (hy : y.v887503) (b : ℝ) :
    w322504.w553964 ((m.F y).step b) = w228818 y.norm b := by
  obtain ⟨J, w513829⟩ := hy.1
  have h := m.normal J y y hy hy (w790118 w513829) y.norm y.norm 0 w513829.v118927
    (by rw [← sq, w513829.v118927]) (by rw [w513829.v118927]; ring) b b
  rw [inf_idem] at h
  rw [h, w585380, w228818]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem w852404 (hx : x.v887503) (ne : x ≠ v665726) (b : ℝ) : val ((w406245 m x).step b) =
    w228818 x.norm b := by
  have hm : v296260 (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.v627964).1 h)
  refine w560912.w222261 hm (w292587 m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (w295865 hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (w295865 hd c).tendsto.comp
      ((w504164 hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (w897303 m (w284078 hx k) c).symm

structure v090508 (y : ℕ → w142571 w656522) (x : w142571 v642603) : Prop where
  chain : x.v887503
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (w406245 m x))
  zero : x = v665726 → ∀ k, y k = v665726

theorem w313222 (hx : x.v887503) : v090508 m (fun k => x.pull k) x :=
  ⟨hx, w292587 m hx, fun h k => by rw [h, w361023]⟩

variable {m} in
theorem v090508.w953035 {y : ℕ → w142571 w656522} (h : v090508 m y x) (b : ℝ) :
    Tendsto (fun k => v560712 ((m.F (y k)).step b) ((w406245 m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = w142571.v665726
  · subst hz
    simp only [h.zero rfl, w990739, w445792, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.v627964).1 e)
  have hm : v296260 (m.M.Sub Unit) = 1 := m.mass
  refine w560912.w809860 hm h.tendsto ?_
  have e : (fun c => val ((w406245 m x).step c)) = fun c => w228818 x.norm c :=
    funext (w852404 m h.chain hz)
  rw [e]
  exact (w295865 hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem w038724 {κ : Type} [Finite κ] {x : κ → w142571 v642603} (hx : ∀ i, (x i).v887503)
    {g : Equiv.Perm (v257026 v642603)} (hg : w663204 g) : ∃ h : ℕ → Equiv.Perm (v257026 w656522),
      (∀ k, w663204 (h k)) ∧ ∀ i,
          v090508 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := w181075 x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.w831673 (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).v887503 := w348829.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (w292587 m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).v426630 Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = v665726 := ((hx i).1.v627964).1 (by
    rw [← (hx i).1.w381395 ⟨I₀, hI₀⟩, e, w895962])
  simp only [this, w361023, w903153]

theorem w748548 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → w142571 v642603}
    {y : κ → ℕ → w142571 w656522} (h : ∀ i, v090508 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => w322504.w553964 (w104239 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (w322504.w553964 (w104239 v fun i => (w406245 m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).w953035 (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (w771426 v _ _)) lim

theorem w885701 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 v642603)
    (a : κ → ℝ)
    (g : Equiv.Perm (v257026 v642603)) (hx : ∀ i, (x i).v887503) (hg : w663204 g) :
    w322504.w553964 (w104239 v fun i => (w406245 m ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (w406245 m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := w038724 m hx hg
  refine tendsto_nhds_unique (w748548 m v ap a) ?_
  refine (w748548 m v (fun i => w313222 m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => w284078 (hx i) k) (hh k)).symm

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (A A' B B' : L) :
    v560712 (A ⊓ B) (A' ⊓ B') ≤ v560712 A A' + v560712 B B' := by
  have e : v560712 (A' ⊓ B) (A' ⊓ B') ≤ v560712 B B' := by
    rw [inf_comm A', inf_comm A']
    exact w899867 _ _ _
  linarith [w654087 (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), w899867 A A' B]

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (A A' B B' : L) :
    v560712 (A ⊔ B) (A' ⊔ B') ≤ v560712 A A' + v560712 B B' := by
  have e : v560712 (A' ⊔ B) (A' ⊔ B') ≤ v560712 B B' := by
    rw [sup_comm A', sup_comm A']
    exact w886451 _ _ _
  linarith [w654087 (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), w886451 A A' B]

private theorem w318761 {L : Type*} [Lattice L] [w919496 L] (A B : L) : |val A - val B| ≤
    v560712 A B := by
  rw [abs_sub_le_iff, v560712]
  constructor <;> linarith [w472769 (le_sup_left : A ≤ A ⊔ B), w472769 (le_sup_right : B ≤ A ⊔ B),
    w472769 (inf_le_left : A ⊓ B ≤ A), w472769 (inf_le_right : A ⊓ B ≤ B)]

private theorem w915566 {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem w123241 {ι : Type} [Fintype ι] (w : w756613 ℚ ({x : w142571 v642603 // x.v887503} × ℝ) ι) :
    Tendsto (fun k => v560712 (w.eval (M := m.M.tov747052) (w647159 w142571.v887503 fun x => m.F (x.pull k)))
      (w.eval (w647159 w142571.v887503 (w406245 m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (w313222 m p.1.2).w953035 p.2
  | bot ι => simp only [w756613.eval, w445792, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact w915566 (fun _ => w678893 _ _) (fun _ => w570256 _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact w915566 (fun _ => w678893 _ _) (fun _ => w665369 _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => w678893 _ _) (fun _ => w322504.w922967 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => w678893 _ _) (fun _ => w322504.w362001 t _ _) ih

theorem w103269 {ι : Type} [Fintype ι] (w : w756613 ℚ ({x : w142571 v642603 // x.v887503} × ℝ) ι) :
    Tendsto (fun k => w322504.w553964 (M := m.M)
        (w.eval (w647159 w142571.v887503 fun x => m.F (x.pull k)))) atTop
      (𝓝 (w322504.w553964 (M := m.M) (w.eval (w647159 w142571.v887503 (w406245 m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← w322504.w230914, ← w322504.w230914]; exact w318761 _ _)) (w123241 m w)

theorem w434491 {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x x' : w142571 N}
    (hc : w882850 I x x') : x.norm ^ 2 = w401833 I x x ∧ x.norm * (w401833 I x x' / x.norm) =
        w401833 I x x' ∧
      (w401833 I x x' / x.norm) ^ 2 + √(w401833 I x' x' - (w401833 I x x' / x.norm) ^ 2) ^ 2 =
          w401833 I x' x' := by
  have hA := hc.1.v118927
  have hC := hc.2.1.v118927
  rw [← Real.sqrt_sq (w142571.v466085 x), hA]
  exact w503673 (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (w908984 hc.1 hc.2.1)

theorem w087988 (hx : x.v887503) (hx' : x'.v887503) (hc : w882850 I x x') :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (w401833 I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = v665726 := (hx.1.v627964).1 h0
    simp only [w361023, w895962, div_zero]
    exact tendsto_const_nhds
  · exact (w053655 hx hx' hc).div (w504164 hx) h0

private theorem w023296 {L : Type*} [Lattice L] [w919496 L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => v560712 (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => v560712 (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact w915566 (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (w318761 _ _)).trans
        (w570256 _ _ _ _)) hU hV

theorem w370710 : w159699 w142571.v887503 (w406245 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := w434491 hc
  rw [← w697792, w677051 (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      w585380 (x.pull k).norm (w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(w401833 (v642603.v923614 k I) (x'.pull k) (x'.pull k) -
          (w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := w817803 k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := w434491 hk
    exact m.normal _ _ _ (w284078 hx k) (w284078 hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := w087988 hx hx' hc
  have hr' := ((w053655 hx' hx' (w443841 hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : w560912.w663959 (w406245 m x) (w406245 m x') = w010032 x.norm (w401833 I x x' / x.norm)
      √(w401833 I x' x' - (w401833 I x x' / x.norm) ^ 2) := by
    refine w133072 (fun k => w010032 _ _ _) (fun a b => ?_)
      (fun f hf w236842 => w256988 (w504164 hx) hq' hr' hf w236842)
    simp only [w560912.w076839, w697792, ← corner]
    exact w023296 ((w313222 m hx).w953035 a) ((w313222 m hx').w953035 b)
  rw [← law, w560912.w076839]
  rfl

theorem w095549 (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.v887503) (hx' : x'.v887503)
    (on : x.w892331 I)
    (w937026 : x'.w892331 I') (hd : Disjoint I I') : w406245 m (x.add x') = w406245 m x ⊞₂ w406245 m x' := by
  refine tendsto_nhds_unique (w292587 m (w348829.add hx hx' on w937026 hd)) ?_
  refine ((w903466.w327532.tendsto _).comp
      ((w292587 m hx).prodMk_nhds (w292587 m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := w820327 k hx on
  obtain ⟨c', o'⟩ := w820327 k hx' w937026
  rw [Function.comp_apply, w264352, m.add _ _ _ _ c c' o o' (w305849 k hd k)]

theorem w786602 : w313321 w142571.v887503 (w406245 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := w503846 hS
  obtain ⟨w', rfl, hw'⟩ := w503846 hT
  obtain ⟨v, w573381⟩ := w756613.w398461.{0} w w'
  have lim := w103269 m v
  simp only [w573381] at lim
  refine tendsto_nhds_unique lim (((w103269 m w).mul (w103269 m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset v642603} (x : w142571 v642603) (a : ℝ), x.v887503 → x.w892331 J →
      (m.F (x.pull k)).step a ∈ w127576 w142571.v887503 m.F (v642603.v923614 k J) := fun x a hx on =>
    ⟨x.pull k, a, w284078 hx k, (w820327 k hx on).2, rfl⟩
  exact (m.prod _ _ (w305849 k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end w357961.w023195
