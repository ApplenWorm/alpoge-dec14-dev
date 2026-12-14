module

public import P.M84051
public import P.M77016

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w353126

theorem w125725 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : w903466.w225675 h ≤ k * r) (hz : w903466.w225675 z = r) (w530770 : k * r ^ 2 - e ≤ w903466.w530770 h z) (w305471 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ w903466.w530770 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ w903466.w603083 z
  constructor
  · have w994276 := w903466.w000746 z h u
    rw [w903466.w044525 z h, w903466.w044525 z u, hz, dist_comm] at w994276
    linarith [mul_le_mul_of_nonneg_left w305471 hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right w305471 pos.le
    · have norm : (w903466.w225675 h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (w903466.w603083 h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ w903466.w530770 h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [w903466.v758105, w903466.w889675, w903466.w126598, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev v272779 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem w994430 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = w837720 K (v272779 N)) (s₁ s₂ : ℤ) : D.v957874 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [w904492.v999155.v957874, hg, w837720, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n k : ℕ}

theorem w620311 (hn : 0 < n) (x : ℤ) : w342176 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [w342176, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem w001125 : Function.Injective (w910115 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem w248558 {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) (w745764 : w369767 fun ω α => E' α ω) (a) :
    w903466.w225675 (ζ E a) = w903466.w225675 (ζ E' a) := by
  rw [← sq_eq_sq₀ (w903466.w603083 _) (w903466.w603083 _), ← w903466.w206583, ← w903466.w206583, h.gram E a a hE,
    h.gram E' a a w745764]

omit [NeZero p] in
theorem w662848 (D : w904492.v999155 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = w837720 _ (v272779 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.w932892 (s₁, s₂)) :
    D.v892529 (s₁, s₂) = v568159 p (fun v => w910115 (N v : ZMod p)) D.z (w910115 ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • w904492.v749107 (w910115 ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [w904492.v749107, w910115, mul_div_cancel₀ _ h₂']
  have w581994 : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • w904492.w004295 (w910115 (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, w904492.w004295, w910115, w837720]⟩
  have scalar := w904492.w519466 D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (w904492.v749107 (w910115 ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [w458405 W.mass p (N := fun v => w910115 (N v : ZMod p)) (w001125.comp hN) fun v => ⟨_, D.int v⟩,
    w372711 W.mass D _ w581994 (by simp [w904492.v749107, w910115]), ← D.w775319 off, point, scalar]
  simp
end Field

theorem w320967 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {N : Fin k → ℤ} (hg : ∀ v, E.w858857 v = v272779 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (w552813 : ∀ E', E.w540751 P E' → E'.w932892 (s₁, s₂) → dist (A.w420401 P (E.v892529 (v385319 (s₁, s₂)))) (E'.v892529 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.w420401 P (E.v892529 (v385319 (s₁, s₂)))) (v568159 (K := AlgebraicClosure (ZMod P)) P (fun v => w910115 (N v : ZMod P))
      (fun v => A.w420401 P (E.z v)) (w910115 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : w637941 P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (w637941 P) P _).1 e))
  obtain ⟨E', red⟩ := E.w492455 P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have w581994 : ∀ v, E'.g v = w837720 _ (v272779 (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.w932892 (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (w994430 E' (w581994 v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← w662848 (W := A.res P) E' w581994 hN h₂ off]
  exact w552813 E' red off

end w357961.w075803.w353126
