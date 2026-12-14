import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012.w538742
open w357961 w357961.w075803 w903466
open w439130.E.w816080 (v405171)

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w228401 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (w827268 : (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z) (w223575 : dist h V ≤ c * w225675 z)
    (hzV : w530770 z V = 2 * w225675 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := w828581 h (c • z) V
  rw [w659468] at hy
  have hn := w909958 (c • z) V
  rw [w889675, w126598] at hn
  have hsq : dist h V ^ 2 ≤ (c * w225675 z) ^ 2 := pow_le_pow_left₀ dist_nonneg w223575 2
  rw [v758105] at hsq
  have hd := v758105 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem w876936 {z V : X} {κ : ℝ}
    (w528567 : w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := v758105 V ((2 : ℝ≥0) • z)
  rw [w889675, w659468, ← w206583, w044525 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← w528567]
  ring_nf

theorem w042148 (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← w224828 c 2 z]
  simpa using w933315 (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem w120597 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (w827268 : (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z) (w223575 : dist h V ≤ c * w225675 z)
    (hzV : w530770 z V = 2 * w225675 z ^ 2 - κ) (w528567 : w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (w228401 w827268 w223575 hzV) (w042148 z V c)
    _ = √(2 * κ) := by rw [zero_add, w876936 w528567]

omit [v767560 X] in
theorem w457648 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * w225675 x := by
  have h := w903466.w373261 c 1 x
  rw [one_smul] at h
  rw [h, w903466.w225675, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : w080701.w630197 p)

theorem w942183 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    v568159 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have w254759 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold v568159
  refine (w080701.w144377 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v w573381
    simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v w573381 hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 w573381
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (w080701.w357515 p _ s w254759).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem w102576 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold v568159
  refine (w080701.w228926 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem w349403 (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : v608917 p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, w225675 (u v.succ.succ) := by
  have hK : Function.Injective (fun v => w910115 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have w286148 := w942183 W hK (u 0) (u 1) (w356867 s)
  calc dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1)
      = dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s))
          (v568159 p (fun v => w910115 (N v : ZMod p)) u' (w356867 s)) := by rw [w286148]
    _ ≤ ∑ v, dist (u v) (u' v) := w102576 W hK u u' _
    _ = ∑ v : Fin k, w903466.w225675 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', w903466.w225675]

end Strong

section w775258
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem w555371 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    w025540 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [w025540]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem w116921 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : w025540 top bot c w α l = w α l := by
  simp [w025540, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem w665341 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (w077111 : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact w077111 α h h'

omit [Fintype B] [DecidableEq σ] in
def w629338 (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem w101651 {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    w629338 bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem w222420 {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    w629338 bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def w446290 (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  w025540 bot top (fun _ => 1) (w155615 (w629338 bot (y - x)) (w025540 top bot (fun _ => x) w))

theorem w108136 {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : w446290 top bot x y w α l = w α l := by
  rw [w446290, w116921 _ _ _ h', w155615, w222420 _ h',
    one_mul, w116921 _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (w821279 : ∀ β β', top β ≠ bot β')
include ht w821279

theorem w419543 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    w446290 top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [w446290, w116921 _ _ _ (fun β' => (w821279 β β').symm), w155615,
    w222420 _ (fun β' => (w821279 β β').symm), one_mul, w555371 ht]

include hb in
theorem w515932 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    w446290 top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [w446290, w555371 hb, w155615, w155615, w101651 hb,
    w222420 _ (fun β' => (w821279 β β').symm), w555371 ht,
    w116921 _ _ _ (fun β' => w821279 β' β)]
  ring

end w775258

section Swap
variable {σ B : Type} {top bot : B → σ}

def w657009 (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem w030309 (ht : Function.Injective top) (β : B) :
    w657009 top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem w779972 (hb : Function.Injective bot) (w821279 : ∀ β β', top β ≠ bot β')
    (β : B) : w657009 top bot (bot β) = top β := by
  rw [w657009, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => w821279 β' β e, hb.extend_apply]

theorem w899153 {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    w657009 top bot α = α := by
  rw [w657009, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem w477929 (ht : Function.Injective top) (hb : Function.Injective bot)
    (w821279 : ∀ β β', top β ≠ bot β') : Function.Involutive (w657009 top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [w030309 ht, w779972 hb w821279]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [w779972 hb w821279, w030309 ht]
  simp only [not_exists] at h h'
  rw [w899153 h h', w899153 h h']

theorem w353994 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (w821279 : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    w446290 top bot x y w ∘ w657009 top bot = w446290 top bot y x w := by
  refine w665341 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, w030309 ht, w515932 ht hb w821279,
      w419543 ht w821279]
  · funext l
    simp only [Function.comp_apply, w779972 hb w821279, w515932 ht hb w821279,
      w419543 ht w821279]
  · funext l
    simp only [Function.comp_apply, w899153 h h', w108136 _ _ _ h h']

end Swap

section Frames
variable {A : v166225} {𝒜 σ : Type} (P : A.w682678)

theorem w940776 {w : σ → 𝒜 → A.v129527} {u : σ → A.v129527} (hw : w999350 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : w999350 P (w155615 u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := w080701.w702044 P.1))
  unfold w999350 w012146 at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [w155615, WittVector.mul_coeff_zero, Units.smul_def]

theorem w308403 {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.v129527}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (w629338 bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [w101651 hb]
  · rw [w222420 _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem w875688 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (w821279 : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.v129527) (Q c : A.v129527)
    (t : v608917 P.1) (h : P.2 Q * t = P.2 c) :
    w771942 top bot t (Matrix.of fun α l => P.2 (w155615 (w629338 bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (w155615 (w629338 bot Q) (w025540 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [w771942, w025540, w155615, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, w101651 hb, w222420 _ (fun β' => (w821279 β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : v501792 A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem w234895 {P : A.w682678} (hP : P ∈ S.W) {E : w648824 A n P 𝒜}
    (w405995 : w369767 fun ω α => E α ω) {w : σ → 𝒜 → A.v129527} {u : σ → A.v129527} (hw : w999350 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.v749107 (w155615 u w) a P E = S.v749107 w a P E := by
  have e := (S.cont P hP).w515110.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) w405995
    hw hu
  simp only [v501792.v749107, w155615, map_mul]
  exact e

end Frames
theorem w930013 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : v608917 p) - (b : v608917 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (w080701.w702044 p) (a : ZMod p) =
      algebraMap (ZMod p) (w080701.w702044 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (w080701.w702044 p)).injective e'

end w439130.w906888.w682013.v992012.w538742
