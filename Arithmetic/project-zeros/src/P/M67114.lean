module

public import P.M44762
public import P.M80661
import P.M01645
import P.M90789
import P.M99325
import P.M47231
import P.M10674
import P.M19347
import P.M62551
import P.M14974
import P.M50030
import P.M68071
import P.M70893
import P.M74183
import P.M88747
import P.M28661
import P.M38668
import P.M04764
import P.M71135

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem w260613 (hW : w883580.w356041) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α))
    (hb : ∀ α, w883580.w849085 n (b α)) (hab : ∀ α i, ∀ μ ∈ v383305 p, a α i μ ≤ b α i μ)
    {h : (w131897 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (w513270 : w838105 δ h (w883580.Cone.v896483 S n b))
    (he : ∀ E : w131897 → σ → ZMod (p ^ n), w369767 E →
      w530770 (w883580.Cone.v896483 S n b E) (w883580.Cone.v896483 S n a E) - w530770 (h E) (w883580.Cone.v896483 S n a E) ≤ e) :
    w838105 (√(2 * e + 4 * δ * √(∑ α, w883580.Cone.v376252 p n (a α) (a α)))) (w883580.Cone.v896483 S n a) h := by
  classical
  set P := w883580.Cone.v896483 S n a
  set M := w883580.Cone.v896483 S n b
  set N := √(∑ α, w883580.Cone.v376252 p n (a α) (a α)) with w902749
  have w716020 : w762319 P := w883580.Cone.w339247 S ha
  have w830720 : w762319 M := w883580.Cone.w339247 S hb
  have w717890 : Le P P := w883580.Cone.w086902 S ha ha fun _ _ _ _ => le_rfl
  have w551916 : Le P M := w883580.Cone.w086902 S ha hb hab
  have w595136 : 0 ≤ N := Real.sqrt_nonneg _
  have w042469 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w225675 (P F) = N := by
    intro F hF
    have h2 : w225675 (P F) ^ 2 = ∑ α, w883580.Cone.v376252 p n (a α) (a α) := by
      rw [← w903466.w206583]; exact w883580.Cone.w241033 S ha ha hF
    rw [w902749, ← h2, Real.sqrt_sq (w903466.w603083 _)]
  have hba : ∀ α, w883580.w849085 n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨w971503, h1⟩, d1, w617143⟩ := hb α
    obtain ⟨w066881, ⟨w643057, h2⟩, d2, w020316⟩ := ha α
    refine ⟨fun m => (m1 m).add (w066881 m), ⟨w971503 + w643057, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, w617143 m hm, w020316 m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ v383305 p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have w887421 : Le P fun F => K • w851296 W F := w883580.Cone.w717079 S ha hK
  have w824006 : w762319 fun F : w131897 → σ → ZMod (p ^ n) => K • w851296 W F := w357961.w560388.v362312.w238697 w236607 K
  have w955478 : ∀ {Γ₁ : Type} (Z : w131897 → Γ₁), w080701.v050344 Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [w903466.v720974]
  have w886974 : w080701.w521195 (0 : W.M.F) := by
    intro q _
    exact (w903466.w468558 q).le
  have w590779 : ∀ {Γ₁ Γ₂ : Type} (X : w131897 → Γ₁) (f : Γ₁ → Γ₂), w704569 (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have w510753 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : w131897 → Γ₁} {Z' : w131897 → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, w080701.w521195 x → w080701.w521195 x' → w080701.w521195 (x ⊞₂ x') →
      w080701.v050344 Z x → w080701.v050344 Z x' → w080701.v050344 Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' w971534
    have := (w986775 hi hx hx' hxx fx fx' w971534 (w955478 Z')).2.2
    simpa only [w903466.w360789] using this
  have w190066 : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : w131897 → Γ₁} {Z' : w131897 → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, w080701.w521195 x → w080701.v050344 Z x → w080701.v050344 Z' y →
      w080701.v050344 Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx w971534 w197121
    have hx0 : w080701.w521195 (x ⊞₂ 0) := by rwa [w903466.w360789 x]
    have := (w986775 hi hx w886974 hx0 fx (w955478 Z) w971534 w197121).2.2
    simpa only [w903466.w360789, w903466.w305512] using this
  rw [w405072]
  intro T hT
  obtain ⟨G, hG, w232560⟩ := w264918 ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have w569026 : w369767 (v908891 G T) := w250976.mpr ⟨hG, hT, w232560⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → w369767 fun ω => f (G ω, T ω) :=
    fun f hf hs => w357961.w075803.w284437.w460177 w569026 f hf hs
  set B : w131897 → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : w131897 → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : w131897 → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : w131897 → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : w131897 → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have w955067 : w369767 (v908891 B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have w677928 : w369767 (v908891 T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have w699601 : w369767 (v908891 R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have w062314 : w369767 (v908891 T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have w166835 : w369767 (v908891 B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have w807159 : w369767 (v908891 B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have w728229 : w369767 (v908891 R (v908891 B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have w495806 : w369767 (v908891 (v908891 B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have w582562 : w369767 (v908891 B (v908891 R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have w452997 : w369767 (v908891 B (v908891 R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have w218735 : w369767 (v908891 (v908891 T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have w921512 : w369767 (v908891 T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have w875474 : w369767 (v908891 R (v908891 B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have w556554 : w369767 (v908891 (v908891 B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have w930537 : w369767 (v908891 (v908891 B R) T) := w569026
  have hB : w369767 B := (w250976.mp w955067).1
  have w609228 : Indep B T := (w250976.mp w955067).2.2
  have hR : w369767 R := (w250976.mp w699601).1
  have w912066 : Indep R T := (w250976.mp w699601).2.2
  have hB₀ : w369767 B₀ := (w250976.mp w166835).1
  have hT₀ : w369767 T₀ := (w250976.mp w062314).1
  have hB' : w369767 B' := (w250976.mp w921512).2.1
  have w031932 : Indep T B' := (w250976.mp w921512).2.2
  have w612599 := (w250976.mp w807159).2.2
  have w692602 := (w250976.mp w728229).2.2
  have w089321 := (w250976.mp w495806).2.2
  have w412457 := (w250976.mp w582562).2.2
  have w337342 := (w250976.mp w452997).2.2
  have w776548 := (w250976.mp w930537).2.2
  have w141281 := (w250976.mp w218735).2.2
  have w787807 := (w250976.mp w875474).2.2
  have w088581 := (w250976.mp w556554).2.2
  have w568150 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.v050344 F (P F) := fun F hF => w716020.eqv.v062926 hF
  have w524152 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.v050344 F (M F) := fun F hF => w830720.eqv.v062926 hF
  have w461042 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.v050344 F (K • w851296 W F) :=
    fun F hF => w824006.eqv.v062926 hF
  have w370917 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.w521195 (P F) := fun F hF => w716020.w252960 F hF
  have iM : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.w521195 (M F) := fun F hF => w830720.w252960 F hF
  have w768789 : ∀ F : w131897 → σ → ZMod (p ^ n), w369767 F → w080701.w521195 (K • w851296 W F) :=
    fun F hF => w824006.w252960 F hF
  have w279730 : w080701.v050344 T (h T) := hh.v062926 hT
  have w792792 : w080701.v050344 T₀ (h T₀) := hh.v062926 hT₀
  have hA : N ^ 2 + ∑ α, w883580.Cone.v376252 p n (b α) (a α) - e ≤
      w530770 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have w547340 : w080701.v050344 (v908891 B₀ T₀) (P B₀) := (w568150 B₀ hB₀).mono (w590779 (v908891 B₀ T₀) Prod.fst)
    have w426763 : w080701.v050344 (v908891 B₀ T₀) (P T₀) := (w568150 T₀ hT₀).mono (w590779 (v908891 B₀ T₀) Prod.snd)
    have w303957 : w080701.v050344 (v908891 B₀ T₀) (h T₀) := w792792.mono (w590779 (v908891 B₀ T₀) Prod.snd)
    have e1 : w530770 ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = w530770 (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [w903466.w661912 (P B₀ ⊞₂ h T₀) (M R)]
      exact w352282.w437832 w692602 (iM R hR) (w524152 R hR) (w849039.w005887 w547340 w303957)
        (w849039.w005887 w547340 w426763)
    have e2 : w530770 (P B₀) (h T₀) = 0 := by
      have := w352282.w437832 w612599 (w370917 B₀ hB₀) (w568150 B₀ hB₀) (w955478 T₀) w792792
      rwa [w903466.w360789 (P B₀), w903466.w468558] at this
    have w694113 : w530770 (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [w903466.w044525, w903466.w539883.w319931, e2, w042469 B₀ hB₀, add_zero]
    have w033666 : w530770 (P B₀ ⊞₂ h T₀) (P T₀) = w530770 (h T₀) (P T₀) :=
      w352282.w437832 w612599 (w370917 B₀ hB₀) (w568150 B₀ hB₀) w792792 (w568150 T₀ hT₀)
    have w574061 := he T₀ hT₀
    have w727708 : w530770 (M T₀) (P T₀) = ∑ α, w883580.Cone.v376252 p n (b α) (a α) := w883580.Cone.w241033 S hb ha hT₀
    have w586233 := w903466.w828581 (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have w389050 : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact w551916 B₀ R w166835
    have w495259 : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact w513270 T R w677928
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [w510753 w089321 (w370917 B₀ hB₀) (iM R hR) (w357961.w560388.v362312.w797064 w716020 w830720 w166835)
        ((w568150 B₀ hB₀).mono (w590779 (v908891 B₀ R) Prod.fst)) ((w524152 R hR).mono (w590779 (v908891 B₀ R) Prod.snd)) w792792, ← hle]
      exact w190066 w412457 (w370917 B hB) (w568150 B hB) ((w524152 R hR).mono (w590779 (v908891 R T₀) Prod.fst))
        (w792792.mono (w590779 (v908891 R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [w510753 w776548 (w370917 B hB) (iM R hR) (w357961.w560388.v362312.w797064 w716020 w830720 (w250976.mp w930537).1)
        ((w568150 B hB).mono (w590779 (v908891 B R) Prod.fst)) ((w524152 R hR).mono (w590779 (v908891 B R) Prod.snd)) w279730]
      exact w190066 w337342 (w370917 B hB) (w568150 B hB) ((w524152 R hR).mono (w590779 (v908891 R T) Prod.fst))
        (w279730.mono (w590779 (v908891 R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := w903466.w933315 _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, w903466.w661912 (M R) (h T₀), w903466.w661912 (M R) (h T)]
      _ ≤ δ := w495259
  have w332825 : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have w760373 : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [w903466.w661912 (P T₀) (P B'), ← w760373]
    exact (w717890 B₀ T₀ w807159).symm
  have w099327 : (P T₀ ⊞₂ P B') ⊞₂ K • w851296 W (v908891 B T) = (P R ⊞₂ P B') ⊞₂ K • w851296 W (v908891 B T) := by
    have w441061 : Setoid.ker (v908891 B T) = Setoid.ker (v908891 T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : w851296 W (v908891 B T) = w851296 W (v908891 T B') := by unfold w851296; rw [w441061]
    have w707145 : w851296 W (v908891 T B') = w851296 W T ⊞₂ w851296 W B' := (w878789 w031932).1
    have w127998 : w080701.v050344 (v908891 T R) (K • w851296 W T) := (w461042 T hT).mono (w590779 (v908891 T R) Prod.fst)
    have n1 := w986775 w141281 (w370917 T₀ hT₀) (w768789 T hT) (w357961.w560388.v362312.w797064 w716020 w824006 w062314)
      ((w568150 T₀ hT₀).mono (w590779 (v908891 T R) fun q => q.2 + q.1)) w127998 (w568150 B' hB') (w461042 B' hB')
    have w570428 := w986775 w141281 (w370917 R hR) (w768789 T hT) (w357961.w560388.v362312.w797064 w716020 w824006 w699601)
      ((w568150 R hR).mono (w590779 (v908891 T R) Prod.snd)) w127998 (w568150 B' hB') (w461042 B' hB')
    have w800729 : P T₀ ⊞₂ K • w851296 W T = P R ⊞₂ K • w851296 W T := w548543 w716020.eqv w887421 hR w912066 id
    rw [hF, w707145, w903466.w658576, n1.2.2, w570428.2.2, w800729]
  obtain ⟨w760178, w421561, w479898⟩ := w369767.w503276 w955067 w088581
  have w168011 : Loc (v908891 B T) := w955067.1
  have w724054 := w506898 w421561 w168011
    (w506898 w421561 w168011 (w804533 w421561 ((w568150 B hB).mono (w590779 (v908891 B T) Prod.fst)))
      (w804533 w421561 (w279730.mono (w590779 (v908891 B T) Prod.snd))))
    (w133913 w421561 ((w524152 R hR).v187697 w479898))
  have w383048 := w506898 w421561 w168011 (w133913 w421561 ((w568150 R hR).v187697 w479898))
    (w804533 w421561 ((w568150 B' hB').mono (w590779 (v908891 B T) fun q => q.1 + q.2)))
  have w285893 := w878805 w421561 w168011 w724054 w383048 K
  have hβ : w530770 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ w530770 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have w674330 := w903466.w828581 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • w851296 W (v908891 B T))
    rw [w099327, w285893, w903466.w659468] at w674330
    linarith
  have w027095 : w530770 ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      w530770 (P B ⊞₂ h T) (P B') + ∑ α, w883580.Cone.v376252 p n (b α) (a α) := by
    have w178452 : w080701.w521195 (M R ⊞₂ P R) := by
      have := (w883580.Cone.w339247 S hba).w252960 R hR
      rwa [w883580.Cone.w422331 S hb ha hR] at this
    have w074350 := w986775 w787807 (iM R hR) (w370917 R hR) w178452 (w524152 R hR) (w568150 R hR)
      (w849039.w005887 ((w568150 B hB).mono (w590779 (v908891 B T) Prod.fst)) (w279730.mono (w590779 (v908891 B T) Prod.snd)))
      ((w568150 B' hB').mono (w590779 (v908891 B T) fun q => q.1 + q.2))
    have w727708 : w530770 (M R) (P R) = ∑ α, w883580.Cone.v376252 p n (b α) (a α) := w883580.Cone.w241033 S hb ha hR
    rw [w903466.w661912 (P B ⊞₂ h T) (M R), w074350.2.1, w727708]
    ring
  have w617143 : w530770 (P B) (h T) = 0 := by
    have := w352282.w437832 w609228 (w370917 B hB) (w568150 B hB) (w955478 T) w279730
    rwa [w903466.w360789 (P B), w903466.w468558] at this
  have w020316 : w530770 (P B') (h T) = 0 := by
    have := w352282.w437832 w031932.symm (w370917 B' hB') (w568150 B' hB') (w955478 T) w279730
    rwa [w903466.w360789 (P B'), w903466.w468558] at this
  have w450578 : w530770 (P B ⊞₂ h T) (h T) = w225675 (h T) ^ 2 := by
    rw [w352282.w437832 w609228 (w370917 B hB) (w568150 B hB) w279730 w279730, w903466.w206583]
  have w370372 : w225675 (P B ⊞₂ h T) ^ 2 = N ^ 2 + w225675 (h T) ^ 2 := by
    rw [w903466.w909958, w617143, w042469 B hB]; ring
  have w631926 : w225675 (P B' ⊞₂ h T) ^ 2 = N ^ 2 + w225675 (h T) ^ 2 := by
    rw [w903466.w909958, w020316, w042469 B' hB']; ring
  have hS0 : w225675 (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := w903466.w933315 (P B₀) (P T₀) 0 0
    rw [w903466.w360789 (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := w042469 B₀ hB₀
    have e2 : dist (P T₀) 0 = N := w042469 T₀ hT₀
    have w694113 : w225675 (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : w530770 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - w530770 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (w903466.w000746 _ _ _).trans (mul_le_mul hS0 w389050 dist_nonneg (by linarith))
  have c1 := w903466.w044525 (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : w530770 (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = w530770 ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [w903466.w044525, w332825]
  have w294601 := w903466.w828581 (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [w903466.v758105, w370372, w631926, w903466.w044525]
    linarith
  refine w423217 w716020.eqv w279730 hB w609228 ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end w920300.v795985
