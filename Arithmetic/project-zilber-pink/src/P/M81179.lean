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
variable (P : w722610) {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (w573381 : w803745 v) (β : κ → ℝ)
include hf w573381

private theorem w224147 {I I' : Finset v642603} (hd : Disjoint I I') {a b : κ → w142571 v642603}
    (ha : ∀ i, (a i).w892331 I) (hb : ∀ i, (b i).w892331 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).v818032 := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).v818032 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, w903466.w809199,
      (P.rep.w499633 w982588 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.v796781 w982588 P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, w573381⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.v796781 w982588 P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, w573381⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.w762187 w982588 P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.w762187 w982588 P.model (pa i) (pab i)).trans (key i).le
private theorem w953695 {m : ℕ} {I : Fin m → Finset v642603} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : v861911 I A) (𝓖 : v861911 I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → w142571 v642603} (hx : ∀ i j, (x i j).w892331 (I j))
    (total : ∀ i, (𝓕.v644959 𝓕.s (x i)).norm = (𝓖.v644959 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.v644959 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.v644959 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.v644959 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, w876644, hg⟩ := 𝓕.w707871 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have w601798 : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have w506766 := w224147 P hf w573381 β (𝓕.w537018 ht) (fun i => 𝓕.w744055 (hx i) ht)
    fun i => 𝓕.w744055 (hx i) sF
  have w327731 := w224147 P hf w573381 β (𝓖.w537018 mem) (fun i => 𝓖.w744055 (hx i) mem)
    fun i => 𝓖.w744055 (hx i) w601798
  have mv : f ⟨v, fun i => 𝓖.v644959 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.v644959 t (x i), β⟩ := by
    rw [← hf.w727006.move ⟨v, fun i => 𝓕.v644959 t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.w744055 (hx i) ht⟩, w573381⟩ w876644]
    simp [w911996.w809305, hg _ (hx _)]
  have nR : ∀ i, (𝓖.v644959 (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.v644959 (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := w142571.v057921 (𝓕.w744055 (hx i) ht) (𝓕.w744055 (hx i) sF) (𝓕.w537018 ht)
    have a2 := w142571.v057921 (𝓖.w744055 (hx i) mem) (𝓖.w744055 (hx i) w601798) (𝓖.w537018 mem)
    rw [← 𝓕.w195871 ht, total i] at a1
    rw [← 𝓖.w195871 mem, ← hg _ (hx i), w142571.v818032.w381395 ⟨_, 𝓕.w744055 (hx i) ht⟩ w876644] at a2
    exact le_of_sq_le_sq (by linarith) (w142571.v466085 _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.w195871 ht (x i), funext fun i => 𝓖.w195871 mem (x i)]
  rw [abs_le] at w506766 w327731 ⊢
  constructor <;> linarith [w506766.1, w506766.2, w327731.1, w327731.2]
omit hf w573381 in
private theorem w033158 {m : ℕ} {W : w816265} (c : w895936 m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → w142571 v642603}
    (hx : ∀ j, (x j).w892331 (c.I j)) :
    ((v440608 W c).v644959 ((v440608 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (v440608 W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [v440608]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(v440608 W c).w851348 hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [v440608, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem w473534 {m : ℕ} {W : w816265} (c : w895936 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, v153725 W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → w142571 v642603}
    (hx : ∀ i j, (x i j).w892331 (c.I j)) :
    |f ⟨v, fun i => W.v644959 (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.v644959 (w142571.w849374 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => w548866 W c (hx i), funext fun i => w652019 W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (w953695 P hf w573381 β (v440608 W c) (v425603 W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [v440608] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [v425603] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← w548866 W c (hx i), ← w652019 W c (hx i), W.w065311, c.w908295 (hx i),
      c.v678537 (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    w033158 c hδ (fun j => (hA j).w433116) (hx i)) two_pos.le
end w095208

private theorem w618806 (P : w722610) {f f' : w473935 v642603} (hf : v354363 w142571.v818032 P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ),
      s.v225906 w142571.v818032 → Tendsto (fun i => f (s.w809305 (v333374 i).v644959)) l (𝓝 (f' s))) :
    w275510 f' := by
  intro m c ρ κ _ _ _ v x β w573381 hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.w908295 (hx i)).1, w573381⟩).sub
    (lim ⟨v, fun i => w142571.w849374 (List.ofFn (x i)), β⟩ ⟨fun i => (c.w908295 (hx i)).2, w573381⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    w158017 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      w473534 P hf w573381 β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem w211254 : ∃ W : ℕ → w816265, w816265.w514595 W ∧
    ∀ (P : w722610) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.w981995 W 𝒰 J Δ →
      w275510 J ∧ ∀ ℓ, ℓ.Prime → w275510 (Δ ℓ) := by
  exact ⟨v333374, w219195, fun P 𝒰 J Δ hl h =>
    ⟨w618806 P P.model.v586620 hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      w618806 P (P.model.w025881 hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end w357961
