module

public import P.M44762
public import P.M80661
import P.M01645
import P.M90789
import P.M99325
import P.M62551
import P.M26108
import P.M68071
import P.M19347
import P.M73211
import P.M42698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w784502 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} {y : W.M.F} (hy : v050344 Z y)
    (h : w704569 Z Z') : v050344 Z' y :=
  fun g hg => hy g (w046331.w948667 h hg)

private theorem w390483 {Γ : Type} {Z : w131897 → Γ} {x y : W.M.F} (hx : v050344 Z x) (hy : v050344 Z y) :
    v050344 Z (x ⊞₂ y) :=
  fun g hg => by rw [w497732, hx g hg, hy g hg]

private theorem w901722 {Γ : Type} {Z : w131897 → Γ} {x : W.M.F} (hx : v050344 Z x) (t : ℝ≥0) : v050344 Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem w487091 {Γ₁ Γ₂ w753440 : Type} {Z₁ : w131897 → Γ₁} {Z₂ : w131897 → Γ₂} (f : Γ₁ → Γ₂ → w753440) :
    w704569 (fun ω => f (Z₁ ω) (Z₂ ω)) (v908891 Z₁ Z₂) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem w452037 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : w131897 → Γ₀} (hX : w369767 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : w131897 → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : w369767 Y := by
  have w179044 : Y = f ∘ X := funext hY
  rw [w179044]
  exact hX.comp (w904530 f hf)

private theorem w953938 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem w954852 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem w538586 (hW : w883580.w356041) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, w883580.w849085 n (ξ₁ α))
    (h₂ : ∀ α, w883580.w849085 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ v383305 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ v383305 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (w974735 : ∀ α i, ∀ μ ∈ v383305 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (w127870 : ∀ α i, ∀ μ ∈ v383305 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (w131897 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : w838105 δ₁ (w883580.Cone.v896483 S n ξ₁) h) (hl₂ : w838105 δ₂ (w883580.Cone.v896483 S n ξ₂) h) :
    w838105 (δ₁ + δ₂) (w883580.Cone.v896483 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T w460386
  have hmax : ∀ α, w883580.w849085 n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => w953938 (h₁ α) (h₂ α)
  have w159613 : ∀ α, w883580.w849085 n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => w954852 (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, w778494⟩ := w264918 (σ → ZMod (p ^ n)) w460386.1
  have hX : w369767 (v908891 Δ (v908891 E T)) := w250976.2 ⟨hΔ, w460386, w778494⟩
  let w396367 := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let w141433 := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : w369767 (v908891 E Δ) := w452037 hX (w141433.prod w396367)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [w141433, w396367]⟩) (fun ω => by simp [w141433, w396367])
  have w780697 : w369767 (v908891 (fun ω => E ω + T ω) Δ) := w452037 hX ((w141433 + tt).prod w396367)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w991243 : w369767 (v908891 (fun ω => E ω - Δ ω) T) := w452037 hX ((w141433 - w396367).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have u4 : w369767 (v908891 (fun ω => E ω + T ω - Δ ω) (v908891 E T)) := w452037 hX ((w141433 + tt - w396367).prod (w141433.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w801816 : w369767 (v908891 E (v908891 (fun ω => E ω - Δ ω) T)) := w452037 hX (w141433.prod ((w141433 - w396367).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w287050 : w369767 (v908891 (v908891 E Δ) T) := w452037 hX ((w141433.prod w396367).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w886201 : w369767 (v908891 (v908891 (fun ω => E ω + T ω) Δ) T) := w452037 hX (((w141433 + tt).prod w396367).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w355283 : w369767 (v908891 E (fun ω => E ω - Δ ω)) := w452037 hX (w141433.prod (w141433 - w396367))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [w141433, w396367]⟩) (fun ω => by simp [w141433, w396367])
  have w976103 : w369767 (v908891 (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := w452037 hX ((w141433 + tt).prod (w141433 + tt - w396367))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [w141433, w396367, tt]⟩) (fun ω => by simp [w141433, w396367, tt])
  have w087680 : w369767 E := (w250976.1 w460386).1
  have w173687 : w369767 T := (w250976.1 w460386).2.1
  have w425992 : w369767 fun ω => E ω + T ω := (w250976.1 w780697).1
  have w371077 : w369767 fun ω => E ω + T ω - Δ ω := (w250976.1 u4).1
  have w143549 : w369767 fun ω => E ω - Δ ω := (w250976.1 w991243).1
  have w649682 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, w883580.w849085 n (a α)) → ∀ {F : w131897 → σ → ZMod (p ^ n)}, w369767 F →
      v050344 F (w883580.Cone.v896483 S n a F) := fun ha _ hF => w883580.Cone.w320221 S ha hF
  have w462907 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, w883580.w849085 n (a α)) → ∀ {F : w131897 → σ → ZMod (p ^ n)}, w369767 F →
      w521195 (w883580.Cone.v896483 S n a F) := fun ha F hF => (w883580.Cone.w339247 S ha).w252960 F hF
  have w823534 : v050344 T (h T) := fun g hg => by rw [hh g T w173687, hg]
  have w955478 : v050344 T (0 : W.M.F) := fun g _ => w834850 g
  have w862452 : v050344 Δ (K • w851296 W Δ) := w901722 (w866599 hΔ.1) K
  have w979501 : w521195 (K • w851296 W Δ) := (w386961 hΔ.1).smul K
  have w057925 : v050344 Δ (w883580.Cone.v896483 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • w851296 W Δ) :=
    w390483 (w649682 w159613 hΔ) w862452
  have w569207 := w690541.w891387 S hW w159613 K hΔ
  have w879939 := w296500.w287180 S hW h₁ h₂ hK₁ hK₂ hc w974735 w127870 u1
  have w441057 := w296500.w287180 S hW h₁ h₂ hK₁ hK₂ hc w974735 w127870 w780697
  beta_reduce at w441057
  set w225665 := K • w851296 W Δ with w345919
  set z := w883580.Cone.v896483 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ w225665 with hz
  set P₁ := w883580.Cone.v896483 S n ξ₁ with hP₁
  set P₂ := w883580.Cone.v896483 S n ξ₂ with hP₂
  set Pm := w883580.Cone.v896483 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with w022361
  set U : w131897 → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : w131897 → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : w131897 → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with w745764
  have w727313 : v050344 (v908891 E T) (Pm U) := w784502 (w649682 hmax w425992) (w487091 fun a b => a + b)
  have w303341 : v050344 (v908891 E T) (Pm E) := w784502 (w649682 hmax w087680) (w063112.w918754 E T)
  have w571567 : v050344 (v908891 E T) (h T) := w784502 w823534 (w063112.w240671 E T)
  have w416852 := w408906 w778494 w569207 w057925 (w390483 w727313 w571567) (w390483 w303341 w571567)
  have w746735 := w408906 w778494 w569207 w057925 w727313 w571567
  have w931533 := w408906 w778494 w569207 w057925 w303341 w571567
  have w674330 : Indep E Δ := (w250976.1 u1).2.2
  have w399631 : Indep U Δ := (w250976.1 w780697).2.2
  have w852352 : Indep (v908891 E Δ) T := (w250976.1 w287050).2.2
  have w771264 : Indep (v908891 U Δ) T := (w250976.1 w886201).2.2
  have w743392 : Indep E E' := (w250976.1 w355283).2.2
  have w314678 : Indep U V := (w250976.1 w976103).2.2
  have w249025 : w704569 V (v908891 U Δ) := w487091 fun u d => u - d
  have w438739 : w704569 E' (v908891 E Δ) := w487091 fun u d => u - d
  have w463947 : v050344 (v908891 U Δ) (P₁ U ⊞₂ P₂ V) :=
    w390483 (w784502 (w649682 h₁ w425992) (w063112.w918754 U Δ)) (w784502 (w649682 h₂ w371077) w249025)
  have w733864 : v050344 (v908891 E Δ) (P₁ E ⊞₂ P₂ E') :=
    w390483 (w784502 (w649682 h₁ w087680) (w063112.w918754 E Δ)) (w784502 (w649682 h₂ w143549) w438739)
  have w913010 : w521195 (P₁ U ⊞₂ P₂ V) := (w025576 w314678 (w462907 h₁ w425992) (w649682 h₁ w425992) (w649682 h₂ w371077)).2 (w462907 h₂ w371077)
  have w910165 : w521195 (P₁ E ⊞₂ P₂ E') := (w025576 w743392 (w462907 h₁ w087680) (w649682 h₁ w087680) (w649682 h₂ w143549)).2 (w462907 h₂ w143549)
  have w638235 : w521195 ((P₁ U ⊞₂ P₂ V) ⊞₂ w225665) := by
    rw [w441057]; exact (w025576 w399631 (w462907 hmax w425992) (w649682 hmax w425992) w057925).2 w569207
  have w350301 : w521195 ((P₁ E ⊞₂ P₂ E') ⊞₂ w225665) := by
    rw [w879939]; exact (w025576 w674330 (w462907 hmax w087680) (w649682 hmax w087680) w057925).2 w569207
  have w552637 := (w986775 w771264 w913010 w979501 w638235 w463947 (w784502 w862452 (w063112.w240671 U Δ)) w823534 w955478).2.2
  have w302612 := (w986775 w852352 w910165 w979501 w350301 w733864 (w784502 w862452 (w063112.w240671 E Δ)) w823534 w955478).2.2
  simp only [w360789] at w552637 w302612
  have w532452 : Indep V (v908891 E T) := (w250976.1 u4).2.2
  have w743177 : v050344 (v908891 E T) (P₁ U) := w784502 (w649682 h₁ w425992) (w487091 fun a b => a + b)
  have w192291 : v050344 (v908891 E T) (P₁ E) := w784502 (w649682 h₁ w087680) (w063112.w918754 E T)
  have w640579 := w408906 w532452 (w462907 h₂ w371077) (w649682 h₂ w371077) w743177 w571567
  have w957718 := w408906 w532452 (w462907 h₂ w371077) (w649682 h₂ w371077) w192291 w571567
  have w531433 := w408906 w532452 (w462907 h₂ w371077) (w649682 h₂ w371077) (w390483 w743177 w571567) (w390483 w192291 w571567)
  have w456158 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [w661912 (P₁ U), w661912 (P₁ E), ← w640579.2, ← w957718.2, w531433.1]
    exact hl₁ E T w460386
  have w760360 : Indep E (v908891 E' T) := (w250976.1 w801816).2.2
  have w241294 : w704569 V (v908891 E' T) := by
    intro ω ω' hw
    simp only [v908891, Prod.mk.injEq, w745764] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have w117627 : v050344 (v908891 E' T) (P₂ V) := w784502 (w649682 h₂ w371077) w241294
  have w353182 : v050344 (v908891 E' T) (P₂ E') := w784502 (w649682 h₂ w143549) (w063112.w918754 E' T)
  have w800081 : v050344 (v908891 E' T) (h T) := w784502 w823534 (w063112.w240671 E' T)
  have w292393 := w408906 w760360 (w462907 h₁ w087680) (w649682 h₁ w087680) w117627 w800081
  have w524959 := w408906 w760360 (w462907 h₁ w087680) (w649682 h₁ w087680) w353182 w800081
  have w574061 := w408906 w760360 (w462907 h₁ w087680) (w649682 h₁ w087680) (w390483 w117627 w800081) (w390483 w353182 w800081)
  have w854362 : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← w292393.2, ← w524959.2, w574061.1]
    have h5 := hl₂ E' T w991243
    have w601425 : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, w745764]; abel
    rw [w601425] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := w416852.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ w225665) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ w225665) := by
        rw [w746735.2, w931533.2, w661912 z (Pm U), w661912 z (Pm E), ← w441057, ← w879939, w552637, w302612]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist w225665 w225665 :=
        w903466.w539883.w933315 _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add w456158 w854362

end w920300.v795985
