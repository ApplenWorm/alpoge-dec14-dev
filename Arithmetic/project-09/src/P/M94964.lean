module

public import P.M45001
public import P.M45498
public import P.M51680
public import P.M30878
public import P.M97127
import P.M23618
import P.M42680

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
private theorem w209520 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {σ u w : X}
    (hu : w225675 u ^ 2 ≤ w530770 σ u) (hw : w225675 w ^ 2 ≤ w530770 σ w) (h : w530770 u w ≤ 0) : w225675 u ^ 2 + w225675 w ^ 2 ≤ w225675 σ ^ 2 := by
  have h₁ := w828581 σ u w
  have h₂ := (le_abs_self _).trans (w248048 σ (u ⊞₂ w))
  have h₃ := w909958 u w
  nlinarith [sq_nonneg (w225675 σ - w225675 (u ⊞₂ w))]
open w771171 in
theorem w133651 {w848696 O₁ : v011500 K (w921064 p)} (j : w024512 w848696.a O₁.a) (hc : v088131 w848696.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → v287062 w848696.a) (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : v011500 K (w921064 p)) (i : w024512 O₁.a O₂.a) (Φ : v996760 (((𝒢 i₀).w386463 j).w386463 i) 0),
      (∀ k, Φ.w743117 (((𝒢 k).w386463 j).w386463 i) 0) ∧
      w225675 Φ.w283160 ^ 2 ≤ (((𝒢 i₀).w386463 j).w386463 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ w050415 w403448 cut using fun n => w338304 w848696.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => v996760.w437486 w848696.one hc (Φ n) (w050415 n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) O₁.w767405
  have one : ∀ _ : ℕ, O₁.M.v296260 = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨w029659, hbl⟩, ⟨w680775, w131380⟩, hK, -⟩ := v996760.w645728 E hε fun n => (Φ n).map w848696.one j
  obtain ⟨w306442, ⟨w701271, hbq⟩, ⟨w380583, w960417⟩, -⟩ :=
    v996760.w645728 (E.v163401 (v918804 p)) hε fun n => (Ψ n).map w848696.one (j.v163401 (v918804 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).w240265 w848696.one j (w403448 n k), ?_⟩
  simp only [v996760.w858229, v996760.w038745, w024512.w102110] at w029659 hbl w680775 w131380 w701271 hbq w380583 w960417
  replace hbq : w306442.w283160 = E.U.lim fun n => j.w392085 (Ψ n).w283160 := hbq
  replace w960417 : w306442.sig = E.U.lim fun n => j.w392085 (Ψ n).sig := w960417
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.w392085 (w825630 p 0 1) w306442.w283160 := ⟨_, rfl⟩
  have w049763 : w = E.U.lim fun n => j.w392085 (w848696.a.w392085 (w825630 p 0 1) (Ψ n).w283160) := by
    simp only [hw, hbq, E.w820520 _ w701271, j.w861383]
  have w731930 : v970510 (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.w392085 (w848696.a.w392085 (w825630 p 0 1) (Ψ n).w283160) :=
    w701271.w575245 fun n => by rw [j.w861383]; exact w322504.w186187 _ _ _
  have w851052 : w225675 w = w225675 w306442.w283160 := hw ▸ w830403.w750800 _ _ _
  have w775305 : w530770 Φ'.w283160 w ≤ 0 := by
    have lim := hε.mul (E.U.w795797 one w701271)
    rw [zero_mul] at lim
    rw [hbl, w049763]
    refine le_of_tendsto_of_tendsto' (E.U.w826453 one w029659 w731930) lim fun n => ?_
    simpa only [w177984, w178357] using indep n
  have col : w225675 w ^ 2 ≤ w530770 Φ'.sig w := by
    have lim := (E.U.w826453 one w380583 w701271).sub hε
    have lim' := E.U.w826453 one w680775 w731930
    rw [sub_zero, ← w960417, ← hbq, w306442.w215006, ← w851052] at lim
    rw [← w131380, ← w049763] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [w177984] using cut n
  have sum := w209520 Φ'.w215006.ge col w775305
  have low := w306442.w422062 T.src.one
  rw [w021537 O₁.one, w021537 w848696.one, w327699 w848696.one] at low
  rw [Φ'.w661347 T.src.one, w851052] at sum
  rw [w021537 O₁.one, w021537 w848696.one] at sum ⊢
  linarith
theorem v807101 (O : v011500 K (w921064 p)) {ι : Type} [Fintype ι] (𝒢 : ι → v287062 O.a) (h : ∀ i k, v874542 (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (𝒢' : ι → v287062 O'.a) (P : v287062 O'.a),
      (∀ i, d.w891620 (𝒢 i) (𝒢' i)) ∧ (∀ i, v874542 (𝒢' i) P) ∧ w970258 (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := w083346 w383107 O.w767405
  obtain ⟨O₁, w848696, d₁, j, w862875, hc, h₁⟩ := w395794 T.src (fun i => (𝒢 i).w386463 σ.E.i)
    fun i k => (w592739 _).2 (h i k)
  have h₀ : ∀ i k, v874542 (w862875 i) (w862875 k) := fun i k =>
    (w592739 j).1 ((h₁ i).v670676 (h₁ k) ((w592739 _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := w133651 j hc w862875 h₀ i₀
  obtain ⟨w694612, c, b', hgr, hb'⟩ := w630060 (O₂.v163401 (w121142 p w383107)) Φ.b Φ.w881367
  obtain ⟨Q, -, w965006, w254445, hdist, hG⟩ := Φ.w214202 O₂.one hb c hgr hb'
  obtain ⟨w974312, w451989, P, hP, hG'⟩ := Q.w893617 w694612 w965006
  choose G₃ w579846 hQ using fun k => hG _ (hK k)
  choose w915132 w287770 hcomp using fun k => hG' _ (hQ k)
  have w133764 : ∀ k, (σ.E'.i.w954380.trans ((d₁.v163401 _).trans ((i₂.w954380.v163401 _).trans (c.trans w451989)))).w891620
      (𝒢 k) (w915132 k) := fun k =>
    ((w029802 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.v048702 (𝒢 k))).trans
      (((h₁ k).v163401 w383107).trans (((w029802 i₂ _).v163401 w383107).trans ((w579846 k).trans (w287770 k))))
  refine ⟨w974312, _, w915132, P, w133764, hcomp, w890814 w974312.one (hcomp i₀)
    (x := (((w862875 i₀).w386463 j).w386463 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := w327479 (O₂.v163401 (w121142 p w383107)).one ((w579846 i₀).trans (w287770 i₀))
    rw [w500729 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := w841785 w694612.one w451989.tow976979 fun s => Q.F (w924615 s)
    have h₃ : P.v384309 = w980156 (fun s => w451989.tow976979.w392085 (Q.F (w924615 s))) ^ 2 := by
      simp only [v384309, w725965, w980156, fun s => hP _ (w888454 s)]; rfl
    have h₄ : w225675 (P.f 0) = w225675 (Q.F (e p 0)) := by
      rw [f, hP _ (v107074 0)]; exact w305770 _ _
    rw [h₃, h₄]
    exact w254445.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (v107074 0), (w287770 i₀).1, (w579846 i₀).1, w832055]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (w704508 w451989.tow976979).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.w392085 ((((w862875 i₀).w386463 j).w386463 i₂).f 1))
    rw [w823820] at h₂
    simpa [w202324.w392085] using h₂

end w357961.w080701
