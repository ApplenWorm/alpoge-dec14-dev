module

public import P.M25091
public import P.M45001
public import P.M45498
import P.M67619
import P.M31248

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062 w318114 w830403
private theorem v981190 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem w948551 (S : w456370 K (w921064 p)) {X : v287062 S.src.a} {X' : v287062 S.tgt.a}
    (hX : S.d.w891620 X X')
    (z : S.tgt.M.F) (hz : w560912.w746031 X'.V X'.V' z) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext S T) (Φ : v996760 (X.w386463 E.i) 0) (Ψ : v996760 (X.w386463 E.i).v757872 0),
      Φ.w767388 E.i ∧ w530770 (T.d.w392085 (T.src.a.w392085 (w825630 p 0 1) Ψ.sig)) (E.i'.w392085 z) ≤
        w530770 (T.d.w392085 Φ.sig) (E.i'.w392085 z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    w620421 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨w304097, hΦ⟩, -, hpos, w329077⟩ := v996760.w645728 E v981190 Φ
  obtain ⟨w306442, -, ⟨w400838, hΨ⟩, -⟩ := v996760.w645728 (E.v163401 (v918804 p)) v981190 Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← w522376]
  refine ⟨w306442, ⟨fun Z => hpos Z (pos · Z), fun Y => w329077 Y (var · Y)⟩, ?_⟩
  have w731930 : v970510 (hyperfilter ℕ) fun n => S.src.a.w392085 (w825630 p 0 1) (Ψ n).sig :=
    w400838.w575245 fun n => w322504.w186187 _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, v970510 (hyperfilter ℕ) x →
      Tendsto (fun n => w530770 (S.d.w392085 (x n)) z) (hyperfilter ℕ)
        (𝓝 (w530770 (T.d.w392085 (E.U.lim x)) (E.i'.w392085 z))) :=
    fun hx => by
      rw [E.w370537 hx, E.w153684]
      exact E.U'.w826453 (fun _ => S.tgt.one) (hx.w575245 fun n => w524952 _ _) (v970510.const z)
  have L := (lim w731930).sub v981190
  rw [sub_zero, ← E.w820520 _ w400838] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim w304097) le
namespace w342987
variable (σ : w342987 K p)
theorem w235344 {Y γ} (h : σ.v753664 Y γ) : Y.S ^ 2 = γ.w617790 σ.B.m := by
  have hc : ∀ i k, v874542 (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, v287062.w863753]
  choose Φ _ _ w403448 _ using fun n : ℕ =>
    w338304 σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := v996760.w645728 E v981190 Φ
  have sq := (σ.push E.toExt).v896264 (h.push E.toExt) Φ' (hK σ.X (w403448 · 1) 2 le_rfl)
  rwa [w021537 σ.S.src.one, w882689.w708289] at sq
private theorem w044396 {l : ℝ≥0} (hl : w030636 p σ.B.m l) (Φ : v996760 (l • σ.X) 0)
    (Ψ : v996760 (l • σ.v757872.X) 0)
    (h : w530770 (σ.S.d.w392085 (σ.S.src.a.w392085 (w825630 p 0 1) Ψ.sig))
        (σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0) ≤
      w530770 (σ.S.d.w392085 Φ.sig) (σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0)) :
    σ.S.d.w392085 Φ.w283160 = σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 := by
  obtain ⟨n1, -, -, w131380, w065835⟩ := σ.w135072 hl Φ
  obtain ⟨-, -, -, w960417, w832384⟩ := σ.v757872.w135072 (by simpa using hl) Ψ
  set γ := w354910.const (p := p) l
  have w857491 := w758917 σ.B γ.w359030 γ.w929785 zero_ne_one
  have w644468 : σ.v757872.B.w499190 γ.w929785 γ.w359030 1 = σ.B.w499190 γ.w359030 γ.w929785 1 := by
    simp only [w882689.w499190, w882689.w816955, w150260, w810725]
    exact w661912 _ _
  have e1 := (σ.B.w410230 γ.w929785 γ.w359030 1).w828581 (w280460.w499190 (fun δ => w065835 δ 1 le_rfl) _ _).1
    (w857491.w499190 _ _).1
  rw [← w131380, (w857491.w499190 _ _).2, add_zero] at e1
  rw [w202324.w861383] at h
  change w530770 (σ.S.tgt.a.w392085 _ (σ.v757872.S.d.w392085 Ψ.sig)) _ ≤ _ at h
  rw [w960417, w644468, w223838, w159339] at h
  refine w620398 (le_of_eq ?_) ?_
  · rw [w202324.w392085, w305770, n1, σ.w235344 (σ.w807959 l), ← σ.B.w196971 σ.S.tgt.one γ 0,
      w882689.w302125, w882689.w302125]
    congr 1
    ext
    ring
  · rw [w044525, ← e1, w044525]
    refine le_trans ?_ h
    rw [w044525]
    refine le_trans (le_of_eq ?_) (w828581 _ _ _)
    rw [w206583, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← w159339, w909138, w044525, ← w644468]
    exact (w280460.w499190 (B := σ.v757872.B) (fun δ => w832384 δ 1 le_rfl) _ _).2
theorem w576366 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Φ : v996760 ((l • σ.X).w386463 E.i) 0), Φ.w767388 E.i ∧
      T.d.w392085 Φ.w283160 = (σ.push E).B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 := by
  set γ := w354910.const (p := p) l
  have hc := fun δ => (σ.B.v670676 δ γ).congr ⟨rfl, rfl⟩ (σ.B.w721083 l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := w948551 σ.S (σ.w133764.smul l) (σ.B.w499190 γ.w359030 γ.w929785 0)
    ((l • σ.X').w816516.w867545
      (by simpa [w924615, v287062.f] using ((hc γ.w359030).w341521 (0 : ZMod p)).2.1)
      ((hc γ.w929785).w341521 OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := w224826 (w946453 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    w224826 ((congrArg v287062.v757872 (w946453 E.i l σ.X)).trans (w539265 l _)) Ψ
  have w499190 : (σ.push E).B.w499190 γ.w359030 γ.w929785 0 = E.i'.w392085 (σ.B.w499190 γ.w359030 γ.w929785 0) := by
    rw [w882689.w499190, w882689.w499190, w882689.w448779, w882689.w448779]
    exact (w127528 _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).w044396 (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, w499190]; exact le)
private theorem w409602 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.v753664 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, w499469 (l • σ.X) (ε • G) Y₁ ∧ w499469 (ε • G) Y₂ (l • σ.X) ∧
      σ.v753664 Y₁ ((w354910.const l).add (γ.smul ε)) ∧ σ.v753664 Y₂ ((w354910.const l).v412161 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := w699014.v983619 γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.w807959 l).compat.symm
  have hG' : v874542 (ε • G) σ.X := by simpa only [v287062.v660773] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.w891620 (ε • G) (σ.B.w740982 (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.w133764.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have w936743 := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, w049951⟩ :=
    (hG.smul ε).trans (by rw [v287062.v464683]; exact v287062.w196144 σ.X w936743) hc.symm
  refine ⟨_, Y₂, w467018 hc, w049951, ⟨((w467018 hc).v670676 hX hG').symm, ?_⟩,
    ⟨(w049951.w748853 hG' hX).symm, ?_⟩⟩
  · exact (σ.w807959 l).w133764.v078602 cG (w467018 hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.v029875 (σ.w807959 l).w133764 w049951 (σ.B.w107974 fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem w091022 {l : ℝ≥0} (hl : w030636 p σ.B.m l) {G γ} (h : σ.v753664 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : w322504.{0} K} {a' : w696799 (w921064 p) N} (i : w024512 σ.S.src.a a')
    (Φ : v996760 ((l • σ.X).w386463 i) 0) (hΦ : Φ.w767388 i) :
    Φ.w743117 (G.w386463 i) 0 := by
  have hN : N.v296260 = 1 := (w794493 i.w954380.tow976979).trans σ.S.src.one
  have hc : v874542 (G.w386463 i) ((l • σ.X).w386463 i) :=
    (w592739 i).2 (by simpa only [v287062.v660773] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * w316019 ((G.w386463 i).f 0) ((G.w386463 i).h 0) Φ.H₀ ≤ 0 := by
    refine w205423 (D := 4 * ((p + 1) * w225675 ((G.w386463 i).f 0)) ^ 2)
      (w617920 σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.w409602 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := w615214 hN (w928813 s₁ i) (w928813 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [w021537 σ.S.src.one, w021537 σ.S.src.one, w021537 σ.S.src.one, σ.w235344 h₁, σ.w235344 h₂,
      σ.w235344 (σ.w807959 l), w946453 i ε G, w316019, v287062.f, v287062.h, w532822, w093968,
      w659468, w659468, w889675] at b
    rw [w316019, v287062.f, v287062.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := w763553 hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := w865014 hc (by rw [(w270063 G i).1]; exact hΦ.1 G.V)
    (by rw [(w270063 G i).2]; exact hΦ.1 G.V')
  have o := w646004 (G.w386463 i) 0
  have h1 :=
    w559569 ((o.w584887 _).2 (le_antisymm (o.w572674 _) (by rw [w316019] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact w630264 h1
  · exact w630264 h2
end w342987

end w357961.w080701
