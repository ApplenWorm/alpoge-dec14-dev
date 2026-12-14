module

public import P.M48366
public import P.M08298
public import P.M54249
public import P.M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {a g : ℕ → ℝ → ℝ≥0}


theorem w625948 (hT : w841544 sc) {w219439 : ℝ} (w285842 : 1 ≤ w219439) (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : w081091 sc.n a a ≤ w219439 ^ 2) (hgg : w081091 sc.n g g ≤ w219439 ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : v527728 χ) (w173335 : w.w514595 sc Q a)
    (y : w889322 w Δ)
    (hy : ∀ X : w131897 → Δ, w369767 X → w225675 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) w173335.tow223076.tow889322 y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (w187497 : w.w514595 sc Q g)
    {ζ : w551197 w sc q' g} (hζ : w464626 ζ) {X : w131897 → Δ} (hX : w369767 X) :
    w081091 sc.n a g - v670591 sc 1 - 10 * δ * w219439 ≤ w530770 (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨w017283, -, w251178⟩ := hT
  obtain ⟨w808078, w710136⟩ := w662499.small sc.T sc.e w017283 w251178
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w017283
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  clear w017283
  have w098450 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := w662499.w395087 w879478
  have w895695 : Real.log Q ≤ sc.T / 2 := w869645.trans w098450
  set X' : w131897 → ZMod q' := fun o => χ (X o) with hX'
  have w990265 : w704569 X' X := fun ω ω' hω => by simp only [hX', hω]
  have w244651 : w369767 X' := w369767.comp hX hχ
  obtain ⟨B, w955620, hBX⟩ := w080701.w264918 (ZMod Q) hX.1
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨w955620, hX, hBX⟩
  have w228031 : w369767 (v908891 B X') :=
    w250976.2 ⟨w955620, w244651, hBX.mono (fun _ _ hω => hω) w990265⟩
  set B' : w131897 → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have w355788 : w369767 (v908891 B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact w369767.comp w698812 (w080701.w546029 e)
  have w213914 : w369767 B' := (w250976.1 w355788).1
  have hB'X : Indep B' X := (w250976.1 w355788).2.2
  have w649543 : dist (w173335.Y B ⊞₂ y.Y X) (w173335.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X w698812
  have hδ : 0 ≤ δ := le_trans dist_nonneg w649543
  have w800729 : v156606 B (w136914 X') = B' := by
    funext o
    simp [v156606, w136914, hB', hX']
  have hc := ζ.cell Q hQ w895695 w187497 B X' w228031
  rw [w800729] at hc
  set F : w.A.M.F := w851296 w.A.tow058570 B with hF
  have w804405 : w521195 F := w386961 w955620.1
  have w190356 : v050344 B F := w866599 w955620.1
  have w408726 : w521195 (w173335.Y B) := w518011 (A := w.A) (w173335.mean B w955620)
  have w872795 : w521195 (w173335.Y B ⊞₂ F) := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, w173335.mean B w955620, w804405.v463997, add_zero]
  have w970441 : v050344 X (ζ.Y X') := w662499.w858294 w990265 (ζ.fix X' w244651)
  have w047994 := (w986775 hBX w408726 w804405 w872795 (w173335.fix B w955620) w190356 (y.fix X hX) w970441).2.1
  have w260135 := (w986775 hBX w408726 w804405 w872795 (w173335.fix B w955620) w190356 (y.fix X hX) (w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w260135
  have w708818 : w521195 (w173335.Y B') := w518011 (A := w.A) (w173335.mean B' w213914)
  have w675740 : w521195 (w187497.Y B') := w518011 (A := w.A) (w187497.mean B' w213914)
  have w087960 : w521195 (w173335.Y B' ⊞₂ w187497.Y B') := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, w173335.mean B' w213914, w187497.mean B' w213914, add_zero]
  have w645496 := (w986775 hB'X w708818 w675740 w087960 (w173335.fix B' w213914) (w187497.fix B' w213914) (y.fix X hX)
    (w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w645496
  set Y := w173335.Y B ⊞₂ y.Y X with hY
  have w674330 := w366186 Y (w187497.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have w399631 := w828581 Y (w187497.Y B') F
  have w514551 := w366186 (w187497.Y B') Y (w173335.Y B' ⊞₂ y.Y X)
  rw [w044525 (w187497.Y B') Y, w044525 (w187497.Y B') (w173335.Y B' ⊞₂ y.Y X), w645496] at w514551
  have w532452 := w173335.w366186 w w187497 w213914
  have w760360 := w187497.w099495 w w213914
  have w897603 : w225675 (w187497.Y B') ≤ 2 * w219439 := by
    have h0 := w603083 (w187497.Y B')
    have h1 := (abs_le.1 w760360).2
    nlinarith
  have w981415 : w225675 Y ≤ 3 * √sc.T := by
    have h1 := w662499.w342624 (w173335.Y B) (y.Y X)
    have h2 := w173335.w847700 w w955620
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : w530770 Y (ζ.Y X' ⊞₂ F) = w530770 (w173335.Y B) F + w530770 (y.Y X) (ζ.Y X') := by
    rw [w661912 (ζ.Y X') F]
    exact w047994
  rw [P1'] at w674330
  have w110546 : w225675 Y * dist (w187497.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc w225675 Y * dist (w187497.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul w981415 hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have w469865 : w225675 (w187497.Y B') * dist Y (w173335.Y B' ⊞₂ y.Y X) ≤ 2 * w219439 * δ :=
    mul_le_mul w897603 w649543 dist_nonneg (by linarith)
  have w032394 : v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [w032394]
  have a1 := abs_le.1 w674330
  have a3 := abs_le.1 w514551
  have w560602 := abs_le.1 w532452
  have w692944 : 0 ≤ δ * w219439 := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, w560602.1, w560602.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem w878325 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {w219439 : ℝ} (w285842 : 1 ≤ w219439)
    (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as w648733 : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, w081091 sc.n (as α) (as α) ≤ w219439 ^ 2)
    (hgg : ∀ α, w081091 sc.n (w648733 α) (w648733 α) ≤ w219439 ^ 2)
    (w173335 : ∀ α, w.w514595 sc (Q α) (as α)) (y : w889322 w (∀ α, ZMod (q α)))
    (hy : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le w961946 (w889322.v361912 fun α => (w173335 α).tow223076.tow889322) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w187497 : ∀ α, w.w514595 sc (Q α) (w648733 α)) {ζ : ∀ α, w551197 w sc (q α) (w648733 α)}
    (hζ : ∀ α, w464626 (ζ α)) {X : w131897 → ∀ α, ZMod (q α)} (hX : w369767 X) :
    ∑ α, w081091 sc.n (as α) (w648733 α) - (v670591 sc 1 + 10 * δ * w219439) * Fintype.card σ ≤
      w530770 (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := by
  classical
  obtain ⟨w017283, -, w251178⟩ := hT
  obtain ⟨w808078, w710136⟩ := w662499.small sc.T sc.e w017283 w251178
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w017283
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  clear w017283
  have w098450 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := w662499.w395087 w879478
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have w595136 : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := w662499.w170198 _
  have w354554 : √N * √N = N := Real.mul_self_sqrt w595136
  have w800707 : 0 ≤ √N := Real.sqrt_nonneg N
  have w941848 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, w955620, hBX⟩ := w080701.w264918 (∀ α, ZMod (Q α)) hX.1
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨w955620, hX, hBX⟩
  set B' : w131897 → ∀ α, ZMod (Q α) := fun o => w961946 (B o) (X o) with hB'
  have w355788 : w369767 (v908891 B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (w961946 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [w961946]
        right_inv := fun p => by ext α <;> simp [w961946] }
    exact w369767.comp w698812 (w080701.w546029 e)
  have w213914 : w369767 B' := (w250976.1 w355788).1
  have hB'X : Indep B' X := (w250976.1 w355788).2.2
  have hBc := (w834876 (E := fun α ω => B ω α)).1 w955620
  have w344089 := (w834876 (E := fun α ω => B' ω α)).1 w213914
  have w406998 : w369767 (fun ω α => (B ω α, X ω α)) :=
    w369767.comp w698812 (w080701.w546029
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨w841965, w021286⟩ := (w834876 (E := fun α ω => (B ω α, X ω α))).1 w406998
  have w327966 : ∀ α, w369767 fun o => X o α := fun α => (w250976.1 (w841965 α)).2.1
  have w649543 : dist ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B ⊞₂ y.Y X)
      ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X w698812
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg w649543
  have w692944 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne w595136 (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) w595136
  set F : w.A.M.F := w851296 w.A.tow058570 B with hF
  have w804405 : w521195 F := w386961 w955620.1
  have w190356 : v050344 B F := w866599 w955620.1
  have w408726 : w521195 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) :=
    w518011 (A := w.A) ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).mean B w955620)
  have w872795 : w521195 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B ⊞₂ F) := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, (w889322.v361912 fun α => (w173335 α).tow223076.tow889322).mean B w955620, w804405.v463997, add_zero]
  have w047994 := (w986775 hBX w408726 w804405 w872795 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).fix B w955620) w190356
    (y.fix X hX) ((w889322.v361912 fun α => (ζ α).tow889322).fix X hX)).2.1
  have w260135 := (w986775 hBX w408726 w804405 w872795 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).fix B w955620) w190356
    (y.fix X hX) (w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w260135
  have w708818 : w521195 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B') :=
    w518011 (A := w.A) ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).mean B' w213914)
  have w675740 : w521195 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') :=
    w518011 (A := w.A) ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).mean B' w213914)
  have w087960 : w521195 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B' ⊞₂
      (w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, (w889322.v361912 fun α => (w173335 α).tow223076.tow889322).mean B' w213914,
      (w889322.v361912 fun α => (w187497 α).tow223076.tow889322).mean B' w213914, add_zero]
  have w645496 := (w986775 hB'X w708818 w675740 w087960 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).fix B' w213914)
    ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).fix B' w213914) (y.fix X hX) (w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w645496
  have w121811 : ∀ α, (w173335 α).Y (fun o => B' o α) ∈ w816920 w.A (fun o => B' o α) :=
    fun α => ⟨(w173335 α).fix _ (w344089.1 α), (w173335 α).mean _ (w344089.1 α)⟩
  have w407281 : ∀ α, (w187497 α).Y (fun o => B' o α) ∈ w816920 w.A (fun o => B' o α) :=
    fun α => ⟨(w187497 α).fix _ (w344089.1 α), (w187497 α).mean _ (w344089.1 α)⟩
  have w239012 : w530770 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B') ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') =
      ∑ α, w530770 ((w173335 α).Y fun o => B' o α) ((w187497 α).Y fun o => B' o α) :=
    w662499.w448256 w344089.2 w121811 w407281
  have w210908 : w225675 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') ^ 2 =
      ∑ α, w225675 ((w187497 α).Y fun o => B' o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w662499.w448256 w344089.2 w407281 w407281
  have w226879 : ∀ α, (w173335 α).Y (fun o => B o α) ∈ w816920 w.A (fun o => B o α) :=
    fun α => ⟨(w173335 α).fix _ (hBc.1 α), (w173335 α).mean _ (hBc.1 α)⟩
  have w881752 : w225675 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) ^ 2 =
      ∑ α, w225675 ((w173335 α).Y fun o => B o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w662499.w448256 hBc.2 w226879 w226879
  have hcell : ∀ α, dist ((w187497 α).Y (fun o => B' o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((w869645 α).trans w098450) (w187497 α) (fun o => B o α) (fun o => X o α) (w841965 α)
    have w800729 : v156606 (fun o => B o α) (w136914 fun o => X o α) = fun o => B' o α := by
      funext o
      simp [v156606, w136914, hB', w961946]
    rwa [w800729] at hc
  have w515200 : ∀ α, w704569 (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', w961946, hω.1, hω.2]
  have w953869 : ∀ α, w704569 (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have w539497 : ∀ α, w704569 (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (w187497 α).Y (fun o => B' o α) ∈ w816920 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨w662499.w858294 (w515200 α) ((w187497 α).fix _ (w344089.1 α)), (w187497 α).mean _ (w344089.1 α)⟩
  have w187845 : ∀ α, w851296 w.A.tow058570 (fun o => B o α) ∈ w816920 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨w662499.w858294 (w953869 α) (w866599 (hBc.1 α).1), (w386961 (hBc.1 α).1).v463997⟩
  have w646542 : ∀ α, (ζ α).Y (fun o => X o α) ∈ w816920 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨w662499.w858294 (w539497 α) ((ζ α).fix _ (w327966 α)), (ζ α).mean _ (w327966 α)⟩
  have w172889 : F = w381257 Finset.univ (fun α => w851296 w.A.tow058570 (fun o => B o α)) :=
    (w950493 w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have w588463 : (w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B' ⊞₂ F =
      w381257 Finset.univ (fun α => (w187497 α).Y (fun o => B' o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α)) := by
    rw [w172889]
    exact (w883580.w734171 w.A w021286 mu w187845).2
  have w678882 : (w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ F =
      w381257 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α)) := by
    rw [w172889]
    exact (w883580.w734171 w.A w021286 w646542 w187845).2
  have w502324 := (w883580.w734171 w.A w021286 (fun α => (w471628 w.A _).box _ (mu α) _ (w187845 α))
    (fun α => (w471628 w.A _).box _ (w646542 α) _ (w187845 α))).1
  have w224024 : dist ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B' ⊞₂ F)
      ((w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [w588463, w678882]
    have hs : ∑ α, dist ((w187497 α).Y (fun o => B' o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ w851296 w.A.tow058570 (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← w502324] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg w800707 w404670.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt w595136]
      ring
    have w579870 := dist_nonneg (x := w381257 Finset.univ (fun α => (w187497 α).Y (fun o => B' o α) ⊞₂
      w851296 w.A.tow058570 (fun o => B o α))) (y := w381257 Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      w851296 w.A.tow058570 (fun o => B o α)))
    nlinarith
  have w897603 : w225675 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') ≤ 2 * w219439 * √N := by
    have hs1 : ∑ α, w225675 ((w187497 α).Y fun o => B' o α) ^ 2 ≤ N * (4 * w219439 ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * w219439 ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((w187497 α).w099495 w (w344089.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * w219439 ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← w210908] at hs1
    have h0 := w603083 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B')
    have hc0 : 0 ≤ 2 * w219439 * √N := mul_nonneg (by linarith) w800707
    nlinarith
  have w529557 : w225675 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, w225675 ((w173335 α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (w173335 α).w847700 w (hBc.1 α)
            have h2 := w603083 ((w173335 α).Y fun o => B o α)
            have h3 := Real.sq_sqrt w404670.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← w881752] at hs1
    have h0 := w603083 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt w595136, Real.sq_sqrt w404670.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B ⊞₂ y.Y X with hY
  have w981415 : w225675 Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := w662499.w342624 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have w110546 : w225675 Y * dist ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B' ⊞₂ F)
      ((w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul w981415 w224024 dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [w354554]
        gcongr
        linarith
  have w469865 : w225675 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') *
      dist Y ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B' ⊞₂ y.Y X) ≤ 2 * w219439 * δ * N := by
    calc _ ≤ 2 * w219439 * √N * (δ * √N) := mul_le_mul w897603 w649543 dist_nonneg (mul_nonneg (by linarith) w800707)
      _ = 2 * w219439 * δ * (√N * √N) := by ring
      _ = 2 * w219439 * δ * N := by rw [w354554]
  have hsum : ∑ α, w081091 sc.n (as α) (w648733 α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, w530770 ((w173335 α).Y fun o => B' o α) ((w187497 α).Y fun o => B' o α) := by
    have h1 : ∑ α, (w081091 sc.n (as α) (w648733 α) - 100 * sc.e * sc.T) ≤
        ∑ α, w530770 ((w173335 α).Y fun o => B' o α) ((w187497 α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((w173335 α).w366186 w (w187497 α) (w344089.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : w530770 Y ((w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ F) =
      w530770 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) F + w530770 (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := by
    rw [w661912 _ F]
    exact w047994
  have w674330 := w366186 Y ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B' ⊞₂ F)
    ((w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ F)
  rw [P1'] at w674330
  have w399631 := w828581 Y ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') F
  have w514551 := w366186 ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') Y
    ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B' ⊞₂ y.Y X)
  rw [w044525 _ Y, w044525 _ ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B' ⊞₂ y.Y X), w645496, w239012] at w514551
  have w032394 : v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [w032394]
  have a1 := abs_le.1 w674330
  have a3 := abs_le.1 w514551
  have w456038 : 0 ≤ δ * N * w219439 := mul_nonneg w692944 (by linarith)
  have w475049 := mul_le_mul_of_nonneg_right w710136 w595136
  have t2 : w530770 Y ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') + w530770 ((w889322.v361912 fun α => (w173335 α).tow223076.tow889322).Y B) F ≤
      w530770 Y ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B' ⊞₂ F) := by
    rw [← w260135]
    exact w399631
  have t1 := a1.2
  have w823203 := a3.1
  have w748634 : ∑ α, w081091 sc.n (as α) (w648733 α) - N * (100 * sc.e * sc.T) - 2 * w219439 * δ * N ≤
      w530770 Y ((w889322.v361912 fun α => (w187497 α).tow223076.tow889322).Y B') := by linarith
  have w874698 : ∑ α, w081091 sc.n (as α) (w648733 α) - N * (100 * sc.e * sc.T) - 2 * w219439 * δ * N - 3 * N * √sc.T / sc.T ≤
      w530770 (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := by linarith
  linear_combination w874698 + w475049 + 8 * w456038

end w920300.w648824

