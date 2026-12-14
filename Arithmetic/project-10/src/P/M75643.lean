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
    w623087 Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.w970104 φ hφ).2.1.2 h.1, fun s => by
    rw [w322333 φ hφ]
    exact (w446086 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem w322718 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).w407179 Λ f s (w322504.w842033 φ hφ z) = 𝔟.w407179 Λ f s z := by
  rw [w657597.w407179, ← w322504.w919229, w657597.w199524 (by simp [w554659]), w657597.w407179]
end Hom

section w756787
variable [DecidableEq K]

theorem w842311 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def v224228 (Λ : w143928 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem w637104 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.v485831 f (γ • s) = v224228 Λ f γ • Λ.v485831 f s := by
  simpa only [w143928.v485831, v224228, RingHom.coe_pow, RingHom.coe_coe] using w842311 ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem w180342 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.w091073 (v224228 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := w199244 (v224228 Λ f γ) (Λ.v485831 f s)
  rw [w657597.at, w657597.at, w657597.w154097, e, w657597.w407761 _ _ hc, w637104]

theorem w451882 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ}
    (h : w623087 Λ x f 𝔟 ε) : w623087 Λ (fun s => x (γ • s)) f (𝔟.w091073 (v224228 Λ f γ)) ε :=
  ⟨(𝔟.w015572 _).2.1.2 h.1, fun s => (w180342 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem w170750 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (v749107 s).1 + r 1 * (v749107 s).2 = 0) :
    ∃ a : K, r = a • w004295 s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [v749107, w004295] using h, by simp [w004295]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [w004295], ?_⟩)⟩
    simpa [v749107, w004295] using eq_neg_of_add_eq_zero_right h

theorem w645824 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (s : OnePoint K) (z : M.F) :
    (𝔟.w091073 γ).v748064 (w004295 s) z = 𝔟.v748064 (w004295 (γ • s)) z := by
  have det : ∀ v : OnePoint K, (w004295 v).det ≠ 0 := fun v => by simp [w554659]
  obtain ⟨c, -, e⟩ := w199244 γ s
  obtain ⟨a, ha⟩ := w170750 (r := (w004295 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination w004295 (γ • s) 0 0 * h₀ + w004295 (γ • s) 0 1 * h₁ +
      c * (w068609 (γ • s) (γ • s)).2 rfl
  rw [← w657597.w332658 (det (γ • s)) 𝔟 γ,
    w657597.w649538 (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem w275483 (γ : GL (Fin 2) K) (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.w091073 (v224228 Λ f γ)).w407179 Λ f s z = 𝔟.w407179 Λ f (γ • s) z := by
  rw [w657597.w407179, w657597.w407179, w645824, w637104]
end w756787

theorem w520219 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [w657597.at, w657597.at, w657597.w776245 _ _ _ (w420380 _), ← w143928.w919103, w143928.w799629]

theorem w051700 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.v485831 1 s) := by
  cases s <;> rfl

theorem w611913 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.w101167 Λ).2.1.2 h.1, fun s => (w520219 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem w995952 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ (fun s => x (Λ.v485831 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (w051700 𝔟 f s).symm ▸ h.2 (Λ.v485831 1 s)⟩

theorem w735274 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).w407179 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.w407179 Λ f (Λ.up 1 s) z := by
  rw [w657597.w407179, w657597.w407179, ← mul_smul, mul_comm (Λ.Q f), mul_smul, w657597.w932965, w143928.w799629, mul_div_assoc]

theorem w396510 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [w143928.Q, pow_succ]
  push_cast
  field_simp

theorem w965497 {x : w775528 Λ M} {y : w775528 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, w623087 Λ x.1 f 𝔟 ε → ∃ g 𝔠, w623087 Λ y.1 g 𝔠 ε ∧ a * (𝔠.v201174 / Λ.Q g) ≤ b * (𝔟.v201174 / Λ.Q f)) :
    a * y.v201174 ≤ b * x.v201174 := by
  simp only [w775528.v201174, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun w305471 => ?_
  obtain ⟨g, 𝔠, w040689, le⟩ := h ε f 𝔟 w305471
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le w040689 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem w350803 {x : w775528 Λ M} {y : w775528 Λ N}
    (h : ∀ ε f 𝔟, w623087 Λ x.1 f 𝔟 ε → ∃ 𝔠, w623087 Λ y.1 f 𝔠 ε ∧ 𝔠.v201174 ≤ 𝔟.v201174) : y.v201174 ≤ x.v201174 := by
  simpa using w965497 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem w902799 {c c' : w775528 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(v560712 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(v560712 x y))
    (h : ∀ f 𝔟 h, c (w775528.gen Λ f 𝔟 h) ≤ c' (w775528.gen Λ f 𝔟 h)) (x : w775528 Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have w305471 : √(v560712 x (w775528.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((w775528.w898529 ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left w305471 hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (w640794 x _ ▸ w305471) hA')
  linarith [h f 𝔟 hb.1]

theorem w004703 {F : w775528 Λ M → w775528 Λ N} (hF : Monotone F) (w573381 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, w775528.v748064 s' z' (F (w775528.gen Λ f 𝔟 h)) = k * 𝔟.w407179 Λ f s z) (x : w775528 Λ M) :
    w775528.v748064 s' z' (F x) = k * w775528.v748064 s z x := by
  have left : ∀ x y, w775528.v748064 s' z' (F x) - w775528.v748064 s' z' (F y) ≤ w225675 z' * √(v560712 x y) := fun x y =>
    (w775528.w253446 ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (w446086 hF w573381 x y)) (w603083 _))
  have right : ∀ x y : w775528 Λ M, k * w775528.v748064 s z x - k * w775528.v748064 s z y ≤ k * w225675 z * √(v560712 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w775528.w253446 ..) hk
  have hz := mul_nonneg hk (w603083 z)
  exact le_antisymm (w902799 (w603083 _) hz left right (fun f 𝔟 hb => by rw [h, w775528.w176096]) x)
    (w902799 hz (w603083 _) right left (fun f 𝔟 hb => by rw [h, w775528.w176096]) x)

section w976979
variable (d : w322504.w976979 M N)

omit [Infinite K] in
theorem w335195 (A B : M.Sub Unit) : v560712 (d.w779923 Unit A) (d.w779923 Unit B) ≤ v560712 A B :=
  w446086 (L' := N.Sub Unit) (d.w779923 Unit).monotone (d.w554937 Unit) A B

theorem w897847 {𝔟 : w657597 M} (h : 𝔟.w015542) (f : ℕ) :
    Tendsto (fun s => v560712 ((𝔟.w954380 d).at Λ f s) (d.w779923 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.w829260 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.w463702 f)).tendsto_cofinite

theorem w174647 (x : w775528 Λ M) :
    ∃ c : w775528 Λ N, Tendsto (fun s => v560712 (c.1 s) (d.w779923 Unit (x.1 s))) cofinite (𝓝 0) :=
  w775528.w278811 fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨w775528.gen Λ f _ (𝔟.w829260 d hb.1).1, ?_⟩
    filter_upwards [(w897847 (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := w654087 ((𝔟.w954380 d).at Λ f s) (d.w779923 Unit (𝔟.at Λ f s)) (d.w779923 Unit (x.1 s))
    have h₂ := w335195 d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, w640794 (x.1 s) (𝔟.at Λ f s)])
end w976979

section w597018
variable {x y : w775528 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem w560047 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => v560712 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine w775528.w668788 (squeeze_zero (fun _ => w858848 _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [w668624 (x.1 s) (g s) (y.1 s), w473026 (h s) (y.1 s), w189959 (x.1 s) (g s),
    w189959 (y.1 s) (g' s), w858848 (g s) (x.1 s), w858848 (y.1 s) (g' s)]

theorem w794871 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => v560712 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (w560047 hx hy fun _ => le_rfl).antisymm (w560047 hy hx fun _ => le_rfl)

theorem w582290 (hx : Tendsto (fun s => v560712 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← w775528.w415611 s x, ← h s]
    exact w318761 _ _))
end w597018

end w378811
end w904492
end w357961
