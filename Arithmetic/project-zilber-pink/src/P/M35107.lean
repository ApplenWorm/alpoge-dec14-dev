import P.M68745
import P.M86607
import P.M22567
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix Polynomial w476069
open w293723 (w875043)
section
variable {n : ℕ} {Lt : w148367 n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : w427199 n F}
end
def w660847 : Prop := w921096 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ x b j : w427199 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.w698149 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ w744042 x → ∃ h : ℕ → w427199 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.w698149 ⊤ e.μ b (h i) ∧ e.w660190 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.w660190 (h i) (g * h i')
theorem w345768 (w644784 : w460388) : w660847 := fun s => by
  obtain ⟨c, c0, w858857⟩ := s.hH.1.w226299
  refine ⟨c, c0, fun p e w410163 hc x b j x1 w838305 w583709 w367541 w462446 w030712 w698452 w630743 w131407 => ?_⟩
  subst w410163
  have σ := e.hH.1
  have w269440 := (w644784.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := w269440.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : w427199 e.s.N e.K, y.map e.σ = y → ∃ y₀ : w427199 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : w427199 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.v885041 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := w858857 c le_rfl _ (w528742 e.W.toSubring c.factorial_ne_zero ((e.w285451 _).2 u))
  obtain ⟨x, rfl⟩ := up x w838305
  obtain ⟨k₀, w450000, ν, z, z0, p1, p2, w042049⟩ := w004011 (O := e.W.comap F.subtype) (w858857 c le_rfl _ (w528742
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.w285451 _).2 u))).2 (w656456 _ ((w951185 σ _).w667625 x1)) (mt (w744042.map _) w131407)
  have w456038 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := w303071 two_ne_zero.isUnit _ (fun _ h => h) w450000
  have w475049 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have w087246 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      w925180 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (w493476 σ w450000), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have w105579 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at w456038 w475049 w087246 w105579
  obtain ⟨i0, w674330, w399631⟩ := w790433 σ w456038
  have w136914 : ∀ ν, k⁻¹ * e.H.w857491 (-ν) e.ϖ * (e.H.w857491 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, w573136, Matrix.one_mul, w399631]
  have hσ : ∀ ν, (k⁻¹ * e.H.w857491 ν e.ϖ).map e.σ = k⁻¹ * e.H.w857491 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (w493476 σ w456038) e.σ.toRingHom).trans (congrArg _ w475049)) ((w956639 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.w857491 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (w665324 le_rfl le_top i0) (w202949 (v011509.w821735 _ _)), ?_⟩,
    ⟨_, w890122 δ hϖ (mul_mem (mul_mem w456038 w630743) i0) (w087246 i j w367541 w030712), ?_⟩, fun i' lt g g1 g2 w731638 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := w698452
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := w736827 (μ := e.μ) γ δ w269440 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem w456038 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (w087246 i b w583709 w462446)
    rw [hσ, inv_eq_right_inv (w136914 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← w136914 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [w042049 g (w656456 _ ((w951185 σ _).w667625 g1)) (cm w731638)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.w857491 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.w857491 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, w692049.w555103.w857491, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (w105579 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.v062926 (Loc.S.mul (w740360 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.v269580.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.w857491 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (w136914 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), w136914, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← w136914 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end w581521.w380013
