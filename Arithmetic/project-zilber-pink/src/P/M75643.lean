module
public import P.M84529

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w378811
open w919496
variable {K : Type} [Field K] {Λ : w143928 K} {M N : w322504.{0} K}

section Hom
variable (φ : M.tov747052.Hom N.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
include hφ

theorem w322333 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.w884748 φ hφ _

theorem w743480 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.w970104 φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [w322333 φ hφ]
  exact (w446086 (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem w322718 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).w407179 Λ f s (w322504.w842033 φ hφ z) = 𝔟.w407179 Λ f s z := by
  have e : Λ.Q f • w322504.w842033 φ hφ z = w322504.w842033 φ hφ (Λ.Q f • z) := (w560912.w903514 _ _ _ _ _).symm
  simp only [w657597.w407179, e]
  rw [w657597.w199524 (by rw [w554659]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section w756787
variable [DecidableEq K]

theorem w842311 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def v224228 (Λ : w143928 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem w316358 (f : ℕ) (s : OnePoint K) :
    Λ.v485831 f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [w143928.v485831, RingHom.coe_pow]; rfl

theorem w637104 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.v485831 f (γ • s) = v224228 Λ f γ • Λ.v485831 f s := by
  rw [w316358, w316358]
  exact OnePoint.map_smul _ γ s

theorem w180342 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.w091073 (v224228 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := w199244 (v224228 Λ f γ) (Λ.v485831 f s)
  simp only [w657597.at]
  rw [w657597.w154097, e, w657597.w407761 _ _ hc, w637104]

theorem w451882 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ}
    (h : w623087 Λ x f 𝔟 ε) : w623087 Λ (fun s => x (γ • s)) f (𝔟.w091073 (v224228 Λ f γ)) ε :=
  ⟨(𝔟.w015572 _).2.1.2 h.1, fun s => by rw [w180342]; exact h.2 _⟩

omit [DecidableEq K] in
theorem w170750 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (v749107 s).1 + r 1 * (v749107 s).2 = 0) :
    ∃ a : K, r = a • w004295 s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [v749107] at h
    fin_cases i <;> simp [w004295, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [v749107] at h
    fin_cases i <;> simp [w004295]
    linear_combination h

theorem w645824 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (s : OnePoint K) (z : M.F) :
    (𝔟.w091073 γ).v748064 (w004295 s) z = 𝔟.v748064 (w004295 (γ • s)) z := by
  obtain ⟨c, -, e⟩ := w199244 γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (w068609 (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (w004295 t).det ≠ 0 := fun t => by simp [w554659]
  obtain ⟨a, ha⟩ := w170750 (r := (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination w004295 (γ • s) 0 0 * e.1 + w004295 (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, w554659, one_mul]; exact γ.det_ne_zero
  rw [← w657597.w649538 (hn s) _ hd ha, w657597.w332658 (hn _)]

theorem w275483 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.w091073 (v224228 Λ f γ)).w407179 Λ f s z = 𝔟.w407179 Λ f (γ • s) z := by
  simp only [w657597.w407179]
  rw [w645824, w637104]
end w756787

theorem w520219 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [w657597.at]
  rw [w657597.w776245 _ _ _ (w420380 _), ← w143928.w919103, w143928.w799629]

theorem w051700 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.v485831 1 s) := by
  rcases s with _ | a <;> rfl

theorem w611913 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.w101167 Λ).2.1.2 h.1, fun s => by rw [w520219]; exact h.2 _⟩

theorem w995952 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ (fun s => x (Λ.v485831 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [w051700]; exact h.2 _⟩

theorem w735274 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).w407179 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.w407179 Λ f (Λ.up 1 s) z := by
  simp only [w657597.w407179]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, w657597.w932965, ← w143928.w799629, mul_div_assoc]

theorem w396510 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [w143928.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem w965497 {x : w775528 Λ M} {y : w775528 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, w623087 Λ x.1 f 𝔟 ε → ∃ g 𝔠, w623087 Λ y.1 g 𝔠 ε ∧ a * (𝔠.v201174 / Λ.Q g) ≤ b * (𝔟.v201174 / Λ.Q f)) :
    a * y.v201174 ≤ b * x.v201174 := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold w775528.v201174
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem w350803 {x : w775528 Λ M} {y : w775528 Λ N}
    (h : ∀ ε f 𝔟, w623087 Λ x.1 f 𝔟 ε → ∃ 𝔠, w623087 Λ y.1 f 𝔠 ε ∧ 𝔠.v201174 ≤ 𝔟.v201174) : y.v201174 ≤ x.v201174 := by
  simpa using w965497 (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem w902799 {c c' : w775528 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(v560712 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(v560712 x y))
    (h : ∀ f 𝔟 h, c (w775528.gen Λ f 𝔟 h) ≤ c' (w775528.gen Λ f 𝔟 h)) (x : w775528 Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := w775528.w575954 x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (w775528.gen Λ f 𝔞 ha) x
  rw [w640794] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (w775528.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem w004703 {F : w775528 Λ M → w775528 Λ N} (hF : Monotone F) (w573381 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, w775528.v748064 s' z' (F (w775528.gen Λ f 𝔟 h)) = k * 𝔟.w407179 Λ f s z) (x : w775528 Λ M) :
    w775528.v748064 s' z' (F x) = k * w775528.v748064 s z x := by
  have l₁ : ∀ x y, w775528.v748064 s' z' (F x) - w775528.v748064 s' z' (F y) ≤ w225675 z' * √(v560712 x y) := fun x y =>
    (w775528.w253446 s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (w446086 hF w573381 x y)) (w603083 _))
  have l₂ : ∀ x y : w775528 Λ M, k * w775528.v748064 s z x - k * w775528.v748064 s z y ≤ k * w225675 z * √(v560712 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (w775528.w253446 s z x y) hk
  have e : ∀ f 𝔟 h, w775528.v748064 s' z' (F (w775528.gen Λ f 𝔟 h)) = k * w775528.v748064 s z (w775528.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, w775528.w176096]
  have n₁ := w603083 z'
  have n₂ := mul_nonneg hk (w603083 z)
  exact le_antisymm (w902799 n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (w902799 n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section w976979
variable (d : w322504.w976979 M N)

omit [Infinite K] in
theorem w335195 (A B : M.Sub Unit) : v560712 (d.w779923 Unit A) (d.w779923 Unit B) ≤ v560712 A B :=
  w446086 (d.w779923 Unit).monotone (d.w554937 Unit) A B

omit [Infinite K] in
private theorem w594712 (f : ℕ) : Function.Injective (Λ.v485831 f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem w897847 {𝔟 : w657597 M} (h : 𝔟.w015542) (f : ℕ) :
    Tendsto (fun s => v560712 ((𝔟.w954380 d).at Λ f s) (d.w779923 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.w829260 d h).2.2.2.comp (w594712 f).tendsto_cofinite

theorem w174647 (x : w775528 Λ M) :
    ∃ c : w775528 Λ N, Tendsto (fun s => v560712 (c.1 s) (d.w779923 Unit (x.1 s))) cofinite (𝓝 0) := by
  refine w775528.w278811 fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨w775528.gen Λ f (𝔟.w954380 d) (𝔟.w829260 d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (w897847 (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := w335195 d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [w640794] at h₂
  calc v560712 ((𝔟.w954380 d).at Λ f s) (d.w779923 Unit (x.1 s)) ≤ _ := w654087 _ (d.w779923 Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end w976979

section w597018
variable {x y : w775528 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem w560047 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => v560712 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => v560712 (x.1 s) (g s) + v560712 (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine w775528.w668788 (squeeze_zero (fun s => w858848 _ _) (fun s => ?_) t)
  show _ ≤ v560712 (x.1 s) (g s) + v560712 (y.1 s) (g' s)
  linarith [w668624 (x.1 s) (g s) (y.1 s), w668624 (g s) (g' s) (y.1 s), w644840 (h s),
    w189959 (x.1 s) (g s), w858848 (g s) (x.1 s), w189959 (y.1 s) (g' s), w858848 (y.1 s) (g' s)]

theorem w794871 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => v560712 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (w560047 hx hy fun _ => le_rfl) (w560047 hy hx fun _ => le_rfl)

theorem w582290 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← w775528.w415611 s x, ← h s]; exact w318761 _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end w597018

end w378811
end w904492
end w357961
