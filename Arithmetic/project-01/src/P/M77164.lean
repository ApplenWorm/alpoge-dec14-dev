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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062 w318114 w830403
theorem w948551 (S : w456370 K (w921064 p)) {X : v287062 S.src.a} {X' : v287062 S.tgt.a} (hX : S.d.w891620 X X')
    (z : S.tgt.M.F) (hz : w560912.w746031 X'.V X'.V' z) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext S T) (Φ : v996760 (X.w386463 E.i) 0) (Ψ : v996760 (X.w386463 E.i).v757872 0), Φ.w767388 E.i ∧
      w530770 (T.d.w392085 (T.src.a.w392085 (w825630 p 0 1) Ψ.sig)) (E.i'.w392085 z) ≤ w530770 (T.d.w392085 Φ.sig) (E.i'.w392085 z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    w620421 S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := w196043 (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨w304097, w322887⟩, -, pos', var'⟩ := v996760.w645728 E hε Φ
  obtain ⟨Ψ₁, -, ⟨w400838, w381964⟩, -⟩ := v996760.w645728 (E.v163401 (v918804 p)) (X := X.v757872) hε Ψ
  obtain ⟨w306442, w733788, -⟩ := w224826 (w522376 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', w306442, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have w626402 : v970510 (Ultrafilter.of atTop) fun n => S.src.a.w392085 (w825630 p 0 1) (Ψ n).sig :=
    w400838.w575245 fun n => by rw [w696799.w392085, w322504.w842033, w560912.w311355]
  have lim : ∀ {x : ℕ → S.src.M.F}, v970510 (Ultrafilter.of atTop) x → Tendsto (fun n => w530770 (S.d.w392085 (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (w530770 (T.d.w392085 (E.U.lim x)) (E.i'.w392085 z))) := fun hx => by
    rw [E.w370537 hx, E.w153684]
    exact E.U'.w826453 (fun _ => S.tgt.one) (hx.w575245 fun n => w524952 _ _) (v970510.const z)
  have h := le_of_tendsto_of_tendsto' ((lim w626402).sub hε) (lim w304097) le
  rwa [sub_zero, ← E.w820520 _ w400838, ← w322887, ← show w306442.sig = E.U.lim _ from w733788.trans w381964] at h
namespace w342987
variable (σ : w342987 K p)
theorem w235344 {Y γ} (h : σ.v753664 Y γ) : Y.S ^ 2 = γ.w617790 σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := w948551 σ.S h.w133764 0
    (((σ.B.w740982 γ).w816516.w584887 _).2 (by rw [w468558, w468558, add_zero]))
  have h₁ := (σ.push E).v896264 (h.push E) Φ
    (w630264 (w763553 (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [w021537 σ.S.src.one, w882689.w708289] at h₁
private theorem w044396 {l : ℝ≥0} (hl : w030636 p σ.B.m l) (Φ : v996760 (l • σ.X) 0) (Ψ : v996760 (l • σ.v757872.X) 0)
    (h : w530770 (σ.S.d.w392085 (σ.S.src.a.w392085 (w825630 p 0 1) Ψ.sig)) (σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0) ≤
      w530770 (σ.S.d.w392085 Φ.sig) (σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0)) :
    σ.S.d.w392085 Φ.w283160 = σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 := by
  set γ : w354910 (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.w135072 hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.v757872.w135072 (by rwa [w882689.w623727]) Ψ
  have flip : ∀ δ δ', σ.v757872.B.w499190 δ δ' 1 = σ.B.w499190 δ' δ 1 := fun δ δ' => by
    rw [w882689.w499190, w882689.w816955, w882689.w816955, w150260, w810725, w661912, w882689.w499190]
  have h₁ : w530770 (σ.S.d.w392085 Ψ.w283160) (σ.B.w499190 γ.w359030 γ.w929785 1) = 0 :=
    flip _ _ ▸ (w280460.w499190 (fun δ => k₂ δ 1 le_rfl) γ.w929785 γ.w359030).2
  have h₂ : w225675 (σ.B.w499190 γ.w359030 γ.w929785 0) ^ 2 ≤
      w530770 (σ.S.d.w392085 (σ.S.src.a.w392085 (w825630 p 0 1) Ψ.sig)) (σ.B.w499190 γ.w359030 γ.w929785 0) := by
    rw [σ.S.d.w861383, ← w159339, w909138, w750800, show σ.S.d.w392085 Ψ.sig = _ from e₂, flip, w044525, ← w206583]
    exact (zero_add _).ge.trans ((add_le_add_left ((w044525 _ _).trans h₁).ge _).trans (w828581 _ _ _))
  obtain ⟨k₃, h₃⟩ := (w758917 σ.B γ.w359030 γ.w929785 zero_ne_one).w499190 γ.w929785 γ.w359030
  rw [e₁, w044525 (_ ⊞₂ _), (σ.B.w410230 _ _ 1).w828581 (w280460.w499190 (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    w044525 _ (σ.S.d.w392085 Φ.w283160)] at h
  refine w620398 (le_of_eq ?_) (h₂.trans h)
  rw [w202324.w392085, w305770, n₁, σ.w235344 (σ.w807959 l), ← (σ.B.w410230 _ _ 0).w362796,
    σ.B.w196971 σ.S.tgt.one]
theorem w576366 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Φ : v996760 ((l • σ.X).w386463 E.i) 0), Φ.w767388 E.i ∧
      T.d.w392085 Φ.w283160 = (σ.push E).B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 := by
  set γ : w354910 (p := p) := .const l
  have keep := fun δ => (σ.B.v670676 δ γ).w341521
  have hz : w560912.w746031 (σ.B.w740982 γ).V (σ.B.w740982 γ).V' (σ.B.w499190 γ.w359030 γ.w929785 0) := (σ.B.w740982 γ).w816516.w867545
    (by simpa only [w699014.w066559] using (keep γ.w359030 (0 : ZMod p)).2.1) (keep γ.w929785 OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := w948551 σ.S (σ.w807959 l).w133764 _ hz
  obtain ⟨Φ', w373885, w525492⟩ := w224826 (w946453 E.i l σ.X) Φ
  obtain ⟨w306442, w631462, -⟩ := w224826 ((congrArg v287062.v757872 (w946453 E.i l σ.X)).trans (w539265 l _)) Ψ
  have w499190 : (σ.push E).B.w499190 γ.w359030 γ.w929785 0 = E.i'.w392085 (σ.B.w499190 γ.w359030 γ.w929785 0) := by
    rw [w882689.w499190, w882689.w448779, w882689.w448779]
    exact (w127528 _ _ _ _).symm
  refine ⟨T, E, Φ, good, w525492 ▸ (σ.push E).w044396 (by rwa [w882689.w708289]) Φ' w306442 ?_⟩
  rwa [w499190, w373885, w631462]
private theorem w409602 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.v753664 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, w499469 (l • σ.X) (ε • G) Y₁ ∧ w499469 (ε • G) Y₂ (l • σ.X) ∧
      σ.v753664 Y₁ ((w354910.const l).add (γ.smul ε)) ∧ σ.v753664 Y₂ ((w354910.const l).v412161 (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := w699014.v983619 γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : v874542 (ε • G) σ.X := by simpa only [v287062.v660773] using h.compat.symm.smul ε 1
  have w766565 := (σ.w807959 l).compat.symm
  have c := h.compat.smul l ε
  have w366285 : σ.S.d.w891620 (ε • G) (σ.B.w740982 (γ.smul ε)) := (h.w133764.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [v287062.v464683] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (w196144 σ.X h₁) c.symm
  exact ⟨_, Y₂, w467018 c, s₂, ⟨((w467018 c).v670676 w766565 cG).symm,
      (σ.w807959 l).w133764.v078602 w366285 (w467018 c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.w748853 cG w766565).symm,
    w366285.v029875 (σ.w807959 l).w133764 s₂ (w699014.w292791 σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem w091022 {l : ℝ≥0} (hl : w030636 p σ.B.m l) {G γ} (h : σ.v753664 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : w322504.{0} K} {a' : w696799 (w921064 p) N} (i : w024512 σ.S.src.a a') (Φ : v996760 ((l • σ.X).w386463 i) 0) (hΦ : Φ.w767388 i) :
    Φ.w743117 (G.w386463 i) 0 := by
  have := σ.B.fin
  have hN : N.v296260 = 1 := (w794493 i.w954380.tow976979).trans σ.S.src.one
  have c : v874542 (G.w386463 i) ((l • σ.X).w386463 i) :=
    (w592739 i).2 (by simpa only [v287062.v660773] using h.compat.symm.smul 1 l)
  have h₀ : w316019 ((G.w386463 i).f 0) ((G.w386463 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (w205423 (D := 4 * ((p + 1) * w225675 ((G.w386463 i).f 0)) ^ 2)
      (w617920 σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.w409602 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := w615214 hN (w928813 s₁ i) (w928813 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [w021537 σ.S.src.one, w021537 σ.S.src.one, w021537 σ.S.src.one, σ.w235344 h₁, σ.w235344 h₂, σ.w235344 (σ.w807959 l),
      w946453 i ε, w316019, f, v287062.h, w532822, w093968, w659468, w659468, w889675] at le
    rw [w316019]
    linarith
  have hV : w560912.w746031 (G.w386463 i).V (G.w386463 i).V' Φ.H₀ :=
    w865014 c ((w270063 G i).1 ▸ hΦ.1 _) ((w270063 G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact w630264 (w559569 ((w646004 _ 0).w943628 (neg_nonpos.1 h₀)) hV)
  · exact w630264 (w763553 c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end w342987

end w357961.w080701
