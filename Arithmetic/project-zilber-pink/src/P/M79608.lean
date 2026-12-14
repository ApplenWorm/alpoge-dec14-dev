import P.M69035
import P.M04007

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888
open w357961.w080701 (w630197)

private theorem w313747 {α L : Type} [Lattice L] {f g : α → L} {x : w689164 α} (h : x.v783589 fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section w816080
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def w112607 {V : Type} [Zero V] (x : G.v995607 dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem w136461 {V : Type} [Zero V] (s : w816080) (β : G.w036615 dep) : (G.w816080.w142726 dep s (V := V) β).v783589 w112607 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem w994405 {V : Type} [Zero V] (s : w816080) : (G.w816080.M dep s (V := V)).v783589 w112607 := by
  unfold G.w816080.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (w689164.w681540 _ _ _).2 ⟨w136461 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact w136461 s β

private theorem w467936 {V : Type} [Zero V] (s : w816080) : (G.w816080.v129527 dep s (V := V)).v783589 w112607 := by
  refine ⟨w994405 s, (w689164.w103885 _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem w394134 {V V' : Type} [Zero V] [Zero V'] (s : w816080) :
    (G.w816080.M dep s (V := V)).map (G.v995607.map fun _ => (0 : V')) = G.w816080.M dep s (V := V') := by
  unfold G.w816080.M
  rcases h : (Finset.univ : Finset (G.w036615 dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [w689164.map, w689164.w707566, List.map_map]
    rfl

private theorem w314790 {V V' : Type} [Zero V] [Zero V'] (s : w816080) :
    (G.w816080.v129527 dep s (V := V)).map (G.v995607.map fun _ => (0 : V')) = G.w816080.v129527 dep s (V := V') := by
  unfold G.w816080.v129527
  show w689164.v011456 _ (w689164.inf _ _) = w689164.inf _ _
  rw [w689164.v011456]
  congr 1
  · exact w394134 s
  · rw [w689164.w362030, List.map_map]
    rfl

private theorem w994346 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : w816080) (f : G.v995607 dep V → L)
    (g : G.v995607 dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.w816080.M dep s (V := V)).eval f = (G.w816080.M dep s (V := V')).eval g := by
  rw [← w394134 (V := V) (V' := V') s, w689164.v803917]
  refine w313747 (w689164.v783589.mono (fun x hx => ?_) (w994405 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem w659422 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : w816080) (f : G.v995607 dep V → L)
    (g : G.v995607 dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.w816080.v129527 dep s (V := V)).eval f = (G.w816080.v129527 dep s (V := V')).eval g := by
  rw [← w314790 (V := V) (V' := V') s, w689164.v803917]
  refine w313747 (w689164.v783589.mono (fun x hx => ?_) (w467936 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end w816080

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem w631590 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.w536022 dep → M) :
    G.v099498 dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.v099498]

omit [Fintype ι] in
private theorem w424948 : Matrix.of (w740474 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [w740474]
  · simp [w740474, h, Ne.symm h]

private theorem w316830 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (w573381 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := w573381 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := w573381 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem w025927 {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (v608917 p)}
    (h : w012146 M) {α γ : σ} (w713276 : α ≠ γ) (χ : v608917 p) : w012146 (M.updateRow α (M α + χ • M γ)) := by
  unfold w012146 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact w316830 h w713276 _

private theorem w573218 : w012146 (Matrix.of (w740474 dep p)) := by
  unfold w012146
  have e : (fun α l => (Matrix.of (w740474 dep p) α l).coeff 0) = fun α => Pi.basisFun (w080701.w702044 p) (G.w536022 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [w740474]
    · simp [w740474, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def v804236 (z : ι → v608917 p) (S : Finset (G.w036615 dep)) : G.w536022 dep → G.w536022 dep → v608917 p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then w740474 dep p α + z (G.w036615.v153197 α.1) • w740474 dep p (α.1, true)
  else w740474 dep p α

omit [Fintype ι] in
private theorem w814935 (z : ι → v608917 p) : v804236 z (∅ : Finset (G.w036615 dep)) = w740474 dep p := by
  funext α
  simp [v804236]

private theorem w291344 (z : ι → v608917 p) : v804236 z (Finset.univ : Finset (G.w036615 dep)) = G.v099498 dep z (w740474 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [v804236, G.v099498]

omit [Fintype ι] in
private theorem w767217 (z : ι → v608917 p) {S : Finset (G.w036615 dep)} {β : G.w036615 dep} (hβ : β ∉ S) :
    Matrix.of (v804236 z (insert β S)) = (Matrix.of (v804236 z S)).updateRow (β, false)
      (Matrix.of (v804236 z S) (β, false) + ((p : v608917 p) ^ 0 * z (G.w036615.v153197 β)) • Matrix.of (v804236 z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [v804236, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [v804236, this]
    · simp [v804236]

variable [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

private theorem w317470 (hξ : w970193 ζ ξ κ) {E : G.w536022 dep → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    (z : ι → v608917 p) {s t : G.w036615 dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.w036615 dep)) :
    w012146 (Matrix.of (v804236 z S)) ∧
      ξ E (Matrix.of (v804236 z S)) (G.wt dep s t) = ξ E (Matrix.of (w740474 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [w814935]; exact ⟨w573218, rfl⟩
  | insert β S hβ ih =>
    rw [w767217 z hβ]
    have ne : ((β, false) : G.w536022 dep) ≠ (β, true) := by simp
    refine ⟨w025927 ih.1 ne _, ?_⟩
    rw [hξ.w381272 E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.w036615.v879376 β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.w036615.v879376 β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p}
  {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ} {E : G.w536022 dep → w131897 → ZMod (p ^ n)}

private theorem w562129 (hξ : w970193 ζ ξ κ) (hE : w369767 fun ω α => E α ω) (σ : ℝ) (a b : G.w036615 dep → ℝ≥0)
    (e : ℝ) : w130487 ξ E (w740474 dep p) σ ⟨0, a, b, e⟩ = G.w616971 ζ E σ ⟨0, a, b, e⟩ := by
  unfold w130487 G.w616971
  rw [w631590, w631590, w424948]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem w139608 (hξ : w970193 ζ ξ κ) (hE : w369767 fun ω α => E α ω) (σ : ℝ) (z : ι → v608917 p)
    {a b : G.w036615 dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    w130487 ξ E (G.v099498 dep z (w740474 dep p)) σ ⟨0, a, b, e⟩ = w130487 ξ E (w740474 dep p) σ ⟨0, a, b, e⟩ := by
  unfold w130487
  rw [w631590, w631590, ← w291344]
  beta_reduce
  rw [(w317470 hξ hE z hab _).2]
end Values

theorem w897160 : w199267 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.w515110
  have hE := d.w405995
  have hB : Nonempty (G.w036615 dep) := ⟨hT.choose⟩
  have w959729 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.w339360]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.w641148] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have w626069 := ok.w722946
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have w444814 : 0 < c := Real.sqrt_pos.2 hq
  have w626065 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : w816080 := ⟨c, P.ε, w444814, hε⟩
  set σ := P.A / c with hσ
  have w163528 : σ ≠ 0 := (div_pos w626069 w444814).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have w679712 : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, w626065]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.w339360
  let x : w689164 (G.v995607 dep (ι → v608917 p)) :=
    G.w816080.M dep s ⊓ .atom ⟨0, w344779 (v834982 dep T), 0, a / σ⟩ ⊔ G.w816080.v129527 dep s
  have w832396 : (G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) = d.w281695.M P :=
    (w994346 s (w130487 ξ E (w740474 dep p) σ) (G.w616971 ζ E σ) (w562129 hξ hE σ)).trans (G.w764462.w224430 d hB hA)
  have w182991 : (G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) = d.w281695.v129527 P :=
    (w659422 s (w130487 ξ E (w740474 dep p) σ) (G.w616971 ζ E σ) (w562129 hξ hE σ)).trans (G.w764462.w156008 d hB hA w679712 hΔ)
  have w619142 : (G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ E (G.v099498 dep z (w740474 dep p)) σ) = d.w281695.M P := by
    rw [← w832396]
    exact w313747 (w689164.v783589.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact w139608 hξ hE σ z hab e)
      (w994405 s))
  have w531115 : (G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ E (G.v099498 dep z (w740474 dep p)) σ) = d.w281695.v129527 P := by
    rw [← w182991]
    exact w313747 (w689164.v783589.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact w139608 hξ hE σ z hab e)
      (w467936 s))
  have w522296 : (w130487 ξ E (G.v099498 dep z (w740474 dep p)) σ) ⟨0, w344779 (v834982 dep T), 0, a / σ⟩ = w825501 ξ E z T a := by
    simp only [w130487, w825501, w631590, div_mul_cancel₀ a w163528, mul_one]
  have w943856 : (w130487 ξ E (w740474 dep p) σ) ⟨0, w344779 (v834982 dep T), 0, a / σ⟩ = d.w281695.Y 0 (w344779 (v834982 dep T)) 0 a := by
    rw [w562129 hξ hE σ, G.w764462.w136967 d, div_mul_cancel₀ a w163528]
    congr 1
    funext β
    simp
  have frame : w012146 (Matrix.of (G.v099498 dep z (w740474 dep p))) := by
    rw [← w291344]
    exact (w317470 hξ hE z (le_refl (0 : G.w036615 dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (w740474 dep p) E (G.v099498 dep z (w740474 dep p)) x hC hE w573218 hE frame
  simp only [x, w689164.w325544, w689164.w148012, w689164.w328088, w832396, w182991, w619142, w531115, w522296, w943856] at this
  rw [← w322504.w230914, ← w322504.w230914]
  exact this.symm

end w439130.w906888.w731238.w893160
