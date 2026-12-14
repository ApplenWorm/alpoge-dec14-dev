module

public import P.M44762
public import P.M80661
import P.M01645
import P.M90789
import P.M99325
import P.M47231
import P.M81169
import P.M94378
import P.M68071
import P.M70893
import P.M74183
import P.M63296
import P.M88747
import P.M28661
import P.M10674
import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.v411299
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

private theorem w819903 (x : X) : w225675 x ^ 2 = w530770 x x := by
  unfold w530770; rw [dist_self]; ring

private theorem w568550 (x y : X) : w530770 x y = w530770 y x := by
  unfold w530770; rw [dist_comm]; ring

private theorem w635224 (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := w933315 u w v w; rw [dist_self] at this; linarith

private theorem w479109 (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := w933315 w u w v; rw [dist_self] at this; linarith

private theorem w632067 (a : ℝ≥0) (x : X) : w225675 (a • x) ^ 2 = (a : ℝ) ^ 2 * w225675 x ^ 2 := by
  rw [w819903, w819903, w335579]; ring

private theorem w462253 (a : ℝ≥0) (x : X) : w225675 (a • x) ≤ a * w225675 x := by
  have h := w632067 a x
  have h1 := w603083 (a • x)
  have h2 : 0 ≤ (a : ℝ) * w225675 x := mul_nonneg a.2 (w603083 x)
  nlinarith [sq_nonneg (w225675 (a • x) - a * w225675 x), sq_nonneg (w225675 (a • x) + a * w225675 x)]

private theorem w337647 (x y : X) : dist x y ≤ w225675 x + w225675 y := by
  unfold w225675; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section w761229
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ : Type}

private theorem w541504 {B : w036615} {Z : w131897 → Γ} {α β : W.M.F} (hα : w903466.w478944 (w851296 W Z) (B.v480196 W) α)
    (hβ : w903466.w478944 (w851296 W Z) (B.v480196 W) β) (hαβ : w903466.w478944 (w851296 W Z) (B.v480196 W) (α ⊞₂ β)) :
    w530770 (α ⊞₂ β) (w851296 W Z) = w530770 α (w851296 W Z) + w530770 β (w851296 W Z) := by
  have h1 := w828581 (w851296 W Z) α β
  have h2 := w828581 (B.v480196 W) α β
  unfold w903466.w478944 at hα hβ hαβ
  rw [w568550 (w851296 W Z) α, w568550 (w851296 W Z) β, w568550 (w851296 W Z) (α ⊞₂ β)] at h1
  rw [w568550 (B.v480196 W) α, w568550 (B.v480196 W) β, w568550 (B.v480196 W) (α ⊞₂ β)] at h2
  linarith

private theorem w979112 {Z : w131897 → Γ} {y : W.M.F} (hy : v050344 Z y) (t : ℝ≥0) : v050344 Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem w728981 {B : w036615} {Z : w131897 → Γ} (hB : B.Is Z) (w512847 : Loc Z) {α β : W.M.F}
    (hα : w903466.w478944 (w851296 W Z) (B.v480196 W) α) (hβ : w903466.w478944 (w851296 W Z) (B.v480196 W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • w851296 W Z = α ⊞₂ (β ⊞₂ t • w851296 W Z) := by
  set F := w851296 W Z
  have hF : w903466.w478944 F (B.v480196 W) F := v795985.w804533 hB (w866599 w512847)
  have hαβ := v795985.w506898 hB w512847 hα hβ
  have w034343 : w903466.w478944 F (B.v480196 W) (β ⊞₂ t • F) := v795985.w506898 hB w512847 hβ (v795985.w804533 hB (w979112 (w866599 w512847) t))
  have e1 := w541504 hα hβ hαβ
  have w663594 : w225675 ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = w225675 α ^ 2 + w225675 β ^ 2 + 2 * w530770 α β + (t : ℝ) ^ 2 * w225675 F ^ 2 +
      2 * t * (w530770 α F + w530770 β F) := by
    rw [w909958, w909958, w632067, w659468, e1]; ring
  have nR : w225675 (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = w225675 α ^ 2 + w225675 β ^ 2 + 2 * w530770 α β + (t : ℝ) ^ 2 * w225675 F ^ 2 +
      2 * t * (w530770 α F + w530770 β F) := by
    rw [w909958, w909958, w632067, w659468, v795985.w878805 hB w512847 hα hβ t]; ring
  have p1 : w530770 ((α ⊞₂ β) ⊞₂ t • F) α = w225675 α ^ 2 + w530770 α β + t * w530770 α F := by
    rw [w568550, v795985.w878805 hB w512847 hα hαβ t, w539883.w319931]
  have p2 : w530770 ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      w225675 β ^ 2 + w530770 α β + t * (w530770 α F + w530770 β F) + t * (w530770 β F + t * w225675 F ^ 2) := by
    have w560602 : w530770 (α ⊞₂ β) β = w225675 β ^ 2 + w530770 α β := by
      rw [w568550, w661912, w539883.w319931, w568550 β α]
    rw [w568550, v795985.w878805 hB w512847 w034343 hαβ t, w568550 (β ⊞₂ t • F) (α ⊞₂ β), v795985.w878805 hB w512847 hαβ hβ t,
      w560602, e1, w568550 (β ⊞₂ t • F) F, v795985.w878805 hB w512847 hF hβ t, w568550 F β, ← w819903 F]
  exact w539883.w106394 (le_of_eq (by rw [w663594, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end w761229

section Vars

private theorem w460177 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : w369767 fun ω => f (E ω) :=
  w063112.w523873 h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w960837 (g : w328301) (x : W.M.F) : w225675 (g • x) = w225675 x := by
  unfold w225675
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [w834850]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem w849300 (hW : w883580.w356041) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, w883580.w849085 n (b α))
    {K : ℝ≥0} (w791419 : ∀ α i, ∀ μ ∈ v383305 p, b α i μ ≤ K) {h : (w131897 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : w838105 δ (w883580.Cone.v896483 S n b) h) (hl₂ : w838105 δ h fun E => K • w851296 W E)
    (h₀ : ∀ E : w131897 → σ → ZMod (p ^ n), w369767 E → w225675 (w962033 (h E)) ≤ δ)
    {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    w225675 (h E) ^ 2 - w530770 (w883580.Cone.v896483 S n b E) (h E) ≤
      K * (w530770 (h E) (w851296 W E) - w530770 (w883580.Cone.v896483 S n b E) (w851296 W E)) +
        9 * δ * (K * w225675 (w851296 W E) + w225675 (h E) + w225675 (w883580.Cone.v896483 S n b E) + δ) := by
  set q := w883580.Cone.v896483 S n b
  have hq : w762319 q := w883580.Cone.w339247 S hb
  obtain ⟨Z, -, -, w512847, -⟩ := w945056 ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : w131897 → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : w131897 → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : w131897 → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : w131897 → σ → ZMod (p ^ n) := fun ω => -A ω with w518302
  have w611673 : w369767 (v908891 A X) := w512847
  have w493827 : w369767 (v908891 X A) :=
    w460177 w611673 (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have w898405 : w369767 (v908891 L X) :=
    w460177 w611673 (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have w500889 : w369767 (v908891 A' L) :=
    w460177 w611673 (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have w748681 : w369767 (v908891 A L) :=
    w460177 w611673 (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have w871664 : w369767 A := (w250976.mp w611673).1
  have w275999 : w369767 X := (w250976.mp w611673).2.1
  have w977210 : w369767 L := (w250976.mp w898405).1
  have w318793 : w369767 A' := (w250976.mp w500889).1
  have w580360 : Indep L X := (w250976.mp w898405).2.2
  have w413844 : Indep L A' := (w250976.mp w500889).2.2.symm
  have w022841 : Indep A L := (w250976.mp w748681).2.2
  have w011171 : w704569 A' A := fun ω ω' e => by simp only [w518302, e]
  have w994345 : w704569 A A' := fun ω ω' e => by simpa [w518302] using e
  have w786050 : w851296 W A = w851296 W A' := w715882 w994345 w011171
  have w455243 : v050344 L (q L) := hq.eqv.v062926 w977210
  have w532361 : w521195 (q L) := hq.w252960 L w977210
  have w999046 : v050344 L (h L) := hh.v062926 w977210
  have w711305 : v050344 X (h X) := hh.v062926 w275999
  have w743215 : v050344 A' (h A') := hh.v062926 w318793
  have w103530 : v050344 A' (K • w851296 W A) := w979112 (w786050 ▸ w866599 w318793.1) K
  obtain ⟨w129223, hgA⟩ := w352282.w855205 hE w871664
  obtain ⟨w778375, w977443⟩ := w352282.w855205 hE w977210
  obtain ⟨w281688, w970037⟩ := w352282.w855205 hE w318793
  have w972854 : ∀ (g : w328301) (E' : w131897 → σ → ZMod (p ^ n)), w205776 g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have w716966 : ∀ (g : w328301) (E' : w131897 → σ → ZMod (p ^ n)), w205776 g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have w704305 : ∀ (g : w328301) (E' : w131897 → σ → ZMod (p ^ n)), w205776 g E = E' → w851296 W E' = g • w851296 W E :=
    fun g E' e => by rw [← e]; exact (w700113 g hE.1).symm
  set w387423 := dist (q E) (K • w851296 W E) with w296089
  have hD : dist (q A) (K • w851296 W A) = w387423 := by
    rw [w972854 w129223 A hgA, w704305 w129223 A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, w418689⟩ := w369767.w503276 w977210 w580360
  obtain ⟨B₂, hB₂, w150486⟩ := w369767.w503276 w977210 w413844
  obtain ⟨B₃, w028606, w607781⟩ := w369767.w503276 w871664 w022841
  have w338660 := v795985.w804533 hB₁ w455243
  have w305801 := v795985.w133913 hB₁ (v050344.v187697 w711305 w418689)
  have w657549 := v795985.w804533 hB₂ w455243
  have w794996 := v795985.w133913 hB₂ (v050344.v187697 w743215 w150486)
  have w602890 := v795985.w804533 hB₂ w999046
  have w673482 := v795985.w133913 hB₂ (v050344.v187697 w103530 w150486)
  have w092830 := v795985.w506898 hB₂ w977210.1 w657549 w794996
  have w589393 := v795985.w506898 hB₂ w977210.1 w602890 w673482
  have w188444 := v795985.w133913 w028606 (v050344.v187697 w455243 w607781)
  have w774076 := v795985.w804533 w028606 (w743215.mono w011171)
  have w652165 := v795985.w133913 w028606 (v050344.v187697 w999046 w607781)
  have w865460 := v795985.w506898 w028606 w871664.1 w188444 w774076
  have a1 : (q L ⊞₂ h X) ⊞₂ K • w851296 W L = q L ⊞₂ (h X ⊞₂ K • w851296 W L) := w728981 hB₁ w977210.1 w338660 w305801 K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • w851296 W L = q L ⊞₂ (h A' ⊞₂ K • w851296 W L) := w728981 hB₂ w977210.1 w657549 w794996 K
  have t1 : dist (h A' ⊞₂ K • w851296 W L) (h X ⊞₂ K • w851296 W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L w500889
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X w611673
  have w748634 : dist (h X ⊞₂ K • w851296 W A) (h L ⊞₂ K • w851296 W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A w493827
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • w851296 W A with hx'
  have hxx' : dist x x' ≤ w387423 + 3 * δ := by
    rw [← v795985.w422298 hB₂ w977210.1 w092830 w589393 K]
    have s1 : dist (x ⊞₂ K • w851296 W L) ((q L ⊞₂ h X) ⊞₂ K • w851296 W L) ≤ δ := by
      rw [hx, a2, a1]; exact (w479109 _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • w851296 W L) ((q A ⊞₂ h X) ⊞₂ K • w851296 W L) ≤ δ :=
      (w635224 _ _ _).trans t2
    have w624511 : dist ((q A ⊞₂ h X) ⊞₂ K • w851296 W L) ((K • w851296 W A ⊞₂ h X) ⊞₂ K • w851296 W L) ≤ w387423 :=
      (w635224 _ _ _).trans ((w635224 _ _ _).trans hD.le)
    have w886459 : dist ((K • w851296 W A ⊞₂ h X) ⊞₂ K • w851296 W L) (x' ⊞₂ K • w851296 W L) ≤ δ := by
      rw [w661912 (K • w851296 W A) (h X)]; exact (w635224 _ _ _).trans w748634
    linarith [dist_triangle4 (x ⊞₂ K • w851296 W L) ((q L ⊞₂ h X) ⊞₂ K • w851296 W L)
      ((q A ⊞₂ h X) ⊞₂ K • w851296 W L) ((K • w851296 W A ⊞₂ h X) ⊞₂ K • w851296 W L),
      dist_triangle (x ⊞₂ K • w851296 W L) ((K • w851296 W A ⊞₂ h X) ⊞₂ K • w851296 W L) (x' ⊞₂ K • w851296 W L)]
  have w733626 : w225675 x ^ 2 = w225675 (q E) ^ 2 + w225675 (h E) ^ 2 := by
    have := (w368836.w375557 w413844 w532361 w455243 w743215 w743215 1 1).1
    rw [one_smul] at this
    rw [w819903, this, ← w819903 (h A'), w972854 w778375 L w977443, w716966 w281688 A' w970037, w960837, w960837]; push_cast; ring
  have w871309 : w225675 x' ^ 2 = w225675 (h E) ^ 2 + (K : ℝ) ^ 2 * w225675 (w851296 W E) ^ 2 := by
    have z : w530770 (h L) (w851296 W A) = 0 := (w075432 w022841.symm w999046).2
    rw [hx', w909958, w632067, w659468, z, w716966 w778375 L w977443, w704305 w129223 A hgA, w960837, w960837]; ring
  have w382937 : w530770 x (w851296 W A) = w530770 (h E) (w851296 W E) := by
    rw [hx, w368836.w627729 w413844 w532361 w455243 w743215 (w786050 ▸ w866599 w318793.1), w716966 w281688 A' w970037, w786050,
      w704305 w281688 A' w970037, w446982]
  have w511214 : w530770 x x' = w530770 x (h L) + K * w530770 (h E) (w851296 W E) := by
    rw [hx', v795985.w878805 w028606 w871664.1 w865460 w652165 K, w382937]
  have pr : w530770 x (h L) ≤ w530770 (w831599 L x) (h L) :=
    (w304560 (w140289 (X := W.M.F) L).1 (w140289 L).2 x).2.2.1 (h L) w999046
  have w611388 : w831599 L x = q L ⊞₂ w962033 (h A') := by
    rw [w542026 (Z' := v908891 L (fun _ : w131897 => ())) (w063112.w918754 L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, w680648 w413844 (fun _ _ _ => rfl) w532361 w455243 w743215, w487753]
  have hp0 : w225675 (w962033 (h A')) ≤ δ := h₀ A' w318793
  have w265959 : w530770 x (h L) ≤ w530770 (q E) (h E) + δ * w225675 (h E) := by
    have s := w000746 (h L) (q L ⊞₂ w962033 (h A')) (q L)
    rw [dist_comm, w809199] at s
    rw [w611388] at pr
    have e1 : w530770 (q L) (h L) = w530770 (q E) (h E) := by
      rw [w972854 w778375 L w977443, w716966 w778375 L w977443, w446982]
    have e2 : w225675 (h L) = w225675 (h E) := by rw [w716966 w778375 L w977443, w960837]
    rw [w568550 (h L), w568550 (h L), e1, e2] at s
    nlinarith [w603083 (h E)]
  have w750152 : w387423 ^ 2 = w225675 (q E) ^ 2 + (K : ℝ) ^ 2 * w225675 (w851296 W E) ^ 2 - 2 * (K * w530770 (q E) (w851296 W E)) := by
    rw [w296089, v758105, w632067, w659468]
  have w348618 : w387423 ≤ w225675 (q E) + K * w225675 (w851296 W E) :=
    (w337647 _ _).trans (by linarith [w462253 K (w851296 W E)])
  have hD0 : 0 ≤ w387423 := dist_nonneg
  have w223204 : dist x x' ^ 2 = w225675 x ^ 2 + w225675 x' ^ 2 - 2 * w530770 x x' := v758105 x x'
  have hsq : dist x x' ^ 2 ≤ (w387423 + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := w603083 (q E)
  have h2 := w603083 (h E)
  have h3 := w603083 (w851296 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have w321252 : δ * w387423 ≤ δ * (w225675 (q E) + K * w225675 (w851296 W E)) := mul_le_mul_of_nonneg_left w348618 hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end w920300.v795985.v411299
