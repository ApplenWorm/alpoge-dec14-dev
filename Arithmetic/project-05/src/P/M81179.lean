module

public import P.M02596
import P.M93692
import P.M74089

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w561779
set_option warn.classDefReducibility false
universe u

section w095208
variable (P : w722610) {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (w573381 : w803745 v) (β : κ → ℝ)
include hf w573381

private theorem w224147 {I I' : Finset v642603} (hd : Disjoint I I') {a b : κ → w142571 v642603}
    (ha : ∀ i, (a i).w892331 I) (hb : ∀ i, (b i).w892331 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).v818032 := fun i => ⟨I, ha i⟩
  have w230778 : ∀ i, ((a i).add (b i)).v818032 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, w809199, (P.rep.w499633 w982588 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.v796781 w982588 P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨w230778, w573381⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.w762187 w982588 P.model (w230778 i) (plus i)
  · refine (hf.v796781 w982588 P.model ⟨v, a, β⟩ _ ⟨plus, w573381⟩ w230778).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.w762187 w982588 P.model (plus i) (w230778 i)

private theorem w953695 {m : ℕ} {I : Fin m → Finset v642603} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : v861911 I A) (𝓖 : v861911 I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → w142571 v642603} (hx : ∀ i j, (x i j).w892331 (I j))
    (total : ∀ i, (𝓕.v644959 𝓕.s (x i)).norm = (𝓖.v644959 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.v644959 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.v644959 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.v644959 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, w876644, hg⟩ := 𝓕.w707871 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.w744055 (hx i) ht
  have w937026 := fun i => 𝓖.w744055 (hx i) mem
  have off := fun i => 𝓕.w744055 (hx i) (Finset.sdiff_subset (t := t))
  have w566051 := fun i => 𝓖.w744055 (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.v644959 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.v644959 t (x i), β⟩ := by
    simpa only [w911996.w809305, fun i => hg (x i) (hx i)] using
      hf.w727006.move ⟨v, fun i => 𝓕.v644959 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, w573381⟩ w876644
  have w433116 : ∀ i, (𝓖.v644959 (𝓖.s \ t.image e) (x i)).norm = (𝓕.v644959 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.w195871 ht, 𝓖.w195871 mem] at sq
    rw [w142571.v057921 (on i) (off i) (𝓕.w537018 ht),
      w142571.v057921 (w937026 i) (w566051 i) (𝓖.w537018 mem), ← hg (x i) (hx i),
      w142571.v818032.w381395 ⟨_, on i⟩ w876644, add_right_inj] at sq
    exact (sq_eq_sq₀ (w142571.v466085 _) (w142571.v466085 _)).1 sq.symm
  have left := w224147 P hf w573381 β (𝓕.w537018 ht) on off
  have right := w224147 P hf w573381 β (𝓖.w537018 mem) w937026 w566051
  simp only [← 𝓕.w195871 ht, ← 𝓖.w195871 mem, matched, w433116] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.v644959 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.v644959 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.v644959 𝓖.s (x i), β⟩)]

omit hf w573381 in
private theorem w033158 {m : ℕ} {W : w816265} (c : w895936 m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → w142571 v642603} (hx : ∀ j, (x j).w892331 (c.I j)) :
    ((v440608 W c).v644959 ((v440608 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have w433116 : ((v440608 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [v440608]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(v440608 W c).w851348 hx Finset.sdiff_subset, w433116, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [v440608, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem w473534 {m : ℕ} {W : w816265} (c : w895936 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, v153725 W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → w142571 v642603}
    (hx : ∀ i j, (x i j).w892331 (c.I j)) :
    |f ⟨v, fun i => W.v644959 (c.pow (x i)), β⟩ - f ⟨v, fun i => W.v644959 (w142571.w849374 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := w953695 P hf w573381 β (v440608 W c) (v425603 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [w548866 W c (hx _), w652019 W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact w033158 c hδ (fun j => (h j).w433116) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← w548866 W c (hx i), ← w652019 W c (hx i), W.w065311 (c.w908295 (hx i)).1,
      W.w065311 (c.w908295 (hx i)).2, c.v678537 (hx i)]
end w095208

private theorem w618806 (P : w722610) {f f' : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ),
      s.v225906 w142571.v818032 → Tendsto (fun i => f (s.w809305 (v333374 i).v644959)) l (𝓝 (f' s))) : w275510 f' := by
  intro m c ρ κ _ _ _ v x β w573381 hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.w908295 (hx i)).1, w573381⟩).sub
    (lim ⟨v, fun i => w142571.w849374 (List.ofFn (x i)), β⟩ ⟨fun i => (c.w908295 (hx i)).2, w573381⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => w158017 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => w473534 P hf w573381 β c hδ.le h hx
  have w285976 : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto w285976 (eventually_mem_nhdsWithin.mono small)))

theorem w211254 : ∃ W : ℕ → w816265, w816265.w514595 W ∧ ∀ (P : w722610) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.w981995 W 𝒰 J Δ → w275510 J ∧ ∀ ℓ, ℓ.Prime → w275510 (Δ ℓ) :=
  ⟨v333374, w219195, fun P _ _ _ h𝒰 lim => ⟨w618806 P P.model.v586620 h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => w618806 P (P.model.w025881 hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end w357961
