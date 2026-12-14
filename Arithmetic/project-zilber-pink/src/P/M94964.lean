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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
private theorem w209520 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {σ u w : X}
    (hu : w225675 u ^ 2 ≤ w530770 σ u) (hw : w225675 w ^ 2 ≤ w530770 σ w) (h : w530770 u w ≤ 0) :
    w225675 u ^ 2 + w225675 w ^ 2 ≤ w225675 σ ^ 2 := by
  nlinarith [w828581 σ u w, w909958 u w, (le_abs_self _).trans (w248048 σ (u ⊞₂ w)),
    sq_nonneg (w225675 σ - w225675 (u ⊞₂ w)), w603083 σ, w603083 (u ⊞₂ w)]

open w771171 in
theorem w133651 {w848696 O₁ : v011500 K (w921064 p)} (j : w024512 w848696.a O₁.a) (hc : v088131 w848696.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → v287062 w848696.a) (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : v011500 K (w921064 p)) (i : w024512 O₁.a O₂.a) (Φ : v996760 (((𝒢 i₀).w386463 j).w386463 i) 0),
      (∀ k, Φ.w743117 (((𝒢 k).w386463 j).w386463 i) 0) ∧
      w225675 Φ.w283160 ^ 2 ≤ (((𝒢 i₀).w386463 j).w386463 i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) O₁.w767405
  choose Φ Ψ hst w847363 w469651 using fun n : ℕ =>
    w338304 w848696.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨w753228, hu⟩, ⟨w684822, hs⟩, hk, -⟩ :=
    v996760.w645728 E t0 fun n => (Φ n).map w848696.one j
  obtain ⟨w306442, ⟨w514042, w573381⟩, ⟨w731930, hw⟩, -⟩ :=
    v996760.w645728 (E.v163401 (v918804 p)) t0 fun n => (Ψ n).map w848696.one (j.v163401 (v918804 p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).w240265 w848696.one j (w847363 n k), ?_⟩
  set g := w825630 p 0 1
  have tg : v970510 (hyperfilter ℕ) fun n => O₁.a.w392085 g ((Ψ n).map w848696.one (j.v163401 (v918804 p))).w283160 :=
    v970510.w575245 w514042 fun n => w322504.w186187 _ _ _
  have w080144 : T.src.a.w392085 g w306442.w283160 = E.U.lim _ := w573381 ▸ E.w820520 g w514042
  have pr : ∀ n, w530770 ((Φ n).map w848696.one j).w283160 (O₁.a.w392085 g ((Ψ n).map w848696.one (j.v163401 (v918804 p))).w283160) =
      w530770 (Φ n).w283160 (w848696.a.w392085 g (Ψ n).w283160) := fun n => by
    rw [v996760.w858229, v996760.w858229]
    exact (congrArg _ (j.w861383 g _).symm).trans (w177984 j _ _)
  have hip : w530770 Φ'.w283160 (T.src.a.w392085 g w306442.w283160) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ w080144 ▸ E.U.w826453 (fun _ => O₁.one) w753228 tg)
      (by have := t0.mul (E.U.w795797 (fun _ => O₁.one) w514042); rwa [zero_mul] at this) fun n => ?_
    rw [pr, v996760.w858229, w178357]
    exact (Φ n).w437486 w848696.one hc (hst n) (Ψ n)
  have w221939 : w225675 (T.src.a.w392085 g w306442.w283160) ^ 2 ≤ w530770 Φ'.sig (T.src.a.w392085 g w306442.w283160) := by
    rw [w830403.w750800, ← w306442.w215006]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ w573381 ▸ E.U.w826453 (fun _ => O₁.one) w731930 w514042).sub t0; rwa [sub_zero] at this)
      (hs ▸ w080144 ▸ E.U.w826453 (fun _ => O₁.one) w684822 tg) fun n => ?_
    simp only [v996760.w038745, v996760.w858229]
    change w530770 (j.w392085 _) (j.w392085 _) - _ ≤ w530770 (j.w392085 _) (O₁.a.w392085 g (j.w392085 _))
    rw [← j.w861383, w177984, w177984]
    exact w469651 n
  have key := w209520 (le_of_eq (Φ'.w215006).symm) w221939 hip
  have hΨ := w306442.w422062 T.src.one
  simp only [Φ'.w661347 T.src.one, w830403.w750800, w021537 O₁.one, w021537 w848696.one,
    w327699 w848696.one] at hΨ key ⊢
  linarith

theorem v807101 (O : v011500 K (w921064 p)) {ι : Type} [Fintype ι] (𝒢 : ι → v287062 O.a)
    (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (𝒢' : ι → v287062 O'.a) (P : v287062 O'.a),
      (∀ i, d.w891620 (𝒢 i) (𝒢' i)) ∧ (∀ i, v874542 (𝒢' i) P) ∧ w970258 (𝒢' i₀) P := by
  obtain ⟨O₁, w848696, d, j, w862875, hc, hd⟩ := w395794 O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := w133651 j hc w862875
    (fun i k => (w592739 j).1 ((hd i).v670676 (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := w083346 w383107 O₂.w767405
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨w694612, c, b', hg, hb'⟩ := w630060 (T.src.v163401 (w121142 p w383107)) Φ₁.b Φ₁.w881367
  obtain ⟨Q, hQ, w278090, hs, hdist, w699658⟩ :=
    Φ₁.w214202 T.src.one
      (by rw [hΦ₁, v996760.w858229, w771171.w178357, w021537 O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, w967363⟩ := w960669.w893617 w694612 Q w278090
  have step : ∀ k, ∃ G : v287062 O'.a,
      ((((d.trans i.w954380).trans σ.E'.i.w954380).trans c).trans d').w891620 (𝒢 k) G ∧ v874542 G P ∧
      G.f 0 = d'.w392085 (c.w392085 (((((w862875 k).w386463 j).w386463 i).w386463 σ.E.i).f 1)) ∧
      ((((w862875 k).w386463 j).w386463 i).w386463 σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := w699658 _ (hΦ₁ ▸ Φ.w240265 O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := w967363 G' hQ'
    have w915672 := ((((hd k).trans (w029802 i _)).trans ((w029802 σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.v048702 _))).trans hc').trans hd'
    exact ⟨G, w915672, hP', by rw [hd'.1, hc'.1, w832055, w758855],
      ((w500729 T.src.one _ w383107).symm.le.trans (w327479 T.src.one hc')).trans
        (w327479 w694612.one hd')⟩
  choose 𝒢' w120650 hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, w120650, hcomp, w890814 O'.one (hcomp i₀)
    (x := ((((w862875 i₀).w386463 j).w386463 i).w386463 σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (w603083 _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have w403388 : ∀ s, P.F (w924615 s) = d'.w392085 (Q.F (w924615 s)) := fun s => hP _ (w888454 s)
    have hR := w841785 w694612.one d'.tow976979 fun s => Q.F (w924615 s)
    change _ ≤ w980156 (fun s => P.F (w924615 s)) ^ 2
    rw [funext w403388, show P.f 0 = d'.w392085 (Q.F (e p 0)) from hP _ (v107074 0), w202324.w392085,
      w305770]
    exact hs.trans (pow_le_pow_left₀ (w603083 _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.w392085 (Q.F (e p 0)) from hP _ (v107074 0), w202324.w392085,
      w202324.w392085, ← w823820, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (w704508 d'.tow976979).dist_le_mul _ _) 2

end w357961.w080701
