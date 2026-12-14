import P.M74285
import P.M30674

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : w131897 → ZMod Q} {a : W.M.F} {y : w583508 W j}

private theorem w127659 (w513829 : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ w307765, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem w995769 (w513829 : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) w513829
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem w482917 {Δ : Type} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) (w513829 : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : w131897 → ZMod (p ^ n), w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w513829)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, w952469, hpr⟩ := v724198.w242266 (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, w952469, le_trans (le_of_eq (w181844.w262259 fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [w398963, w136914]
  · push_cast
    exact w127659 (by linarith) hpn

private theorem w467527 {Γ : Type} {T : w131897 → Γ} {S : Γ → ℤ} (hX : w369767 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (w513829 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (w305471 : ∀ E : w131897 → ZMod (p ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, w633124 X id J T S g ∧ ∃ E : w131897 → ZMod (p ^ n), w369767 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => v040221 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have w029736 := hT.symm
  obtain ⟨g, w711106, w060250⟩ := w749974 (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX w029736
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, w636585, w160181, w436371⟩ := w482917 hX w029736 (by linarith) hm hQ
  have w697661 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := w995769 w513829
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have w764296 : Indep (w205776 g E₀) T := w060250 ▸ w160181.w205776 g
  obtain ⟨w371426, w157607⟩ := w181844.w337273 (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (w636585.w205776 g) w764296
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨w060250, ?_⟩, _, w371426, w157607, w305471 _ w371426 ?_, ?_⟩
  · rw [w181844.w206529 fun ω h => h (congrFun w711106 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ w398963 _ (w136914 X) ω :=
      v724198.w863886 w636585.1 (hX.1.w966344 fun ω ω' h => by simp [w398963, w136914, h]) fun u v => u ≠ v
    have w043798 := w428642 g hloc
    have wrap := w401992 (V := fun ω => S (T ω)) hX
      (w181844.w667195 w029736 fun ω ω' h => by simp only [h]) hS
    refine (w181844.w268309 (w043798.trans_le w436371)
      (wrap.trans (w127659 (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (w995769 w513829)
    simp only [not_not, w205776, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun w711106 ω
    simp only [w398963, w136914] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := w305471 E₀ w636585 (w436371.trans w697661)
    have w418967 : (fun ω => v040221 p j ((fun ω => w205776 g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = w205776 g (v040221 p j ∘ E₀) := funext fun ω => by
      simp only [w659106 hjn, map_sub, map_intCast, sub_add_cancel, w205776, Function.comp_apply]
    rw [w418967, ← hy g _ (w636585.comp (w884073 hjn)), _root_.dist_smul]
    exact h₀

private theorem w781528 (ρ : ℝ≥0) (hX : w369767 X) (hjn : j ≤ n) (w513829 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (w305471 : ∀ E : w131897 → ZMod (p ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    w949109 X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := w467527 hX hT (fun ω => (hS ω).1) hjn w513829 hm hQ hy w305471
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => v040221 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = v040221 p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [w027568 W g ρ a, w889043]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem w342523 (ρ : ℝ≥0) (hX : w369767 X) (hjn : j ≤ n) (w513829 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (w305471 : ∀ E : w131897 → ZMod (p ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : w583508 W j} {b : ℝ} (hq : w838105 b y q) :
    w573637 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, w952469, h₁, h₂⟩ := w467527 hX hT hS hjn w513829 hm hQ hy w305471
  refine ⟨g, hg, ?_⟩
  have hind : Indep (v040221 p j ∘ E) (w398963 (p ^ j) (S ∘ T)) :=
    w181844.w838602 (w181844.w667195 w952469 fun ω ω' h => by simp [w398963, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (w181844.w291054 (hE.comp (w884073 hjn)) hB hind)
  rw [w027568 W g ρ a, ← w658576, ← w658576, w889043]
  gcongr
  set B := w398963 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (v040221 p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (v040221 p j ∘ E) ω + B ω) ⊞₂ q B) (y (v040221 p j ∘ E) ⊞₂ q B) +
        dist (y (v040221 p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((w478103 _ _ _).trans h₂) hle)
          ((w478103 _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem w478423 (w400991 : w544833) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : w626514 p n l θ R t J)
    (hX : w369767 X) (hjn : j ≤ n) (w513829 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (w305471 : ∀ E : w131897 → ZMod (p ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : w583508 W j} {c : ℝ} (hr : Eqv r) (w461320 : Le r fun E => l • w851296 W E)
    (hc : w838105 c r fun E => ρ • y E) : w856118 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE w669738
  obtain ⟨E₁, w371426, -, w984145⟩ := w482917 hX w669738.symm (by linarith) hm hQ
  obtain ⟨h, w653761, hind⟩ := w400991 (T := X) (Z := E) (E := E₁) w669738.symm w371426.1
  set E₀ := w205776 h E₁ with w781891
  have w636585 : w369767 E₀ := w371426.w205776 h
  have w436371 : v780494 (fun ω => E₀ ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ w398963 _ (w136914 X) ω :=
      v724198.w863886 w371426.1 (hX.1.w966344 fun ω ω' h => by simp [w398963, w136914, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((w428642 h hloc).trans_le w984145)
    refine w181844.w262259 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun w653761 ω
    simp only [w781891, w205776, Function.comp_apply, w398963, w136914, hx]
  have w697661 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := w995769 w513829
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := v040221 p j ∘ E₀
  have hD : w369767 D := w636585.comp (w884073 hjn)
  have w952469 : Indep E (v908891 E₀ X) := hind.symm
  have w324854 := w181844.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE w952469
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have w599326 := w181844.shift (f := D) hE w952469 fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have w286148 : w369767 (v908891 E D) :=
    w181844.w291054 hE hD (w181844.w667195 w952469 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) w513829
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have w463900 : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨w023342, -, hJt⟩ := hN.w536605
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := w023342.trans hJt
  have w472331 : w631239 (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have w763468 : v780494 (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ w398963 _ (w136914 X) ω := by
      intro ω w713276 heq
      refine w713276 ?_
      simp only [D, Function.comp_apply, heq, w398963, w136914, w659106 hjn, map_intCast, id]
      push_cast
      rfl
    refine (w181844.w344807 pt).trans (w436371.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) w513829
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := w472331.w734719 hr w461320 w324854.1 w599326.1 w763468
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.w176568
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [w889043]
    exact mul_le_mul_of_nonneg_left (w305471 E₀ w636585 (w436371.trans w697661)) ρ.2
  have w643909 := hc E D w286148
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((w834225 _ _ _).trans ha)
          ((w478103 _ _ _).trans (hF.trans hl))) w643909)
          ((w834225 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem w622275 (w400991 : w544833) : w570073 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn w427981 hy w527694 w305471
  have w513829 : 16 ≤ J := by obtain ⟨-, h4, w513829⟩ := hN.w536605; nlinarith
  have hX : w369767 X := w427981.w405995
  obtain ⟨-, hQ, -⟩ := w427981.size
  exact ⟨w781528 ρ hX hjn w513829 w527694 hQ hy w305471, fun r c hr w461320 hc => w478423 w400991 hN hX hjn w513829 w527694 hQ w305471 hr w461320 hc,
    fun q b hq => w342523 ρ hX hjn w513829 w527694 hQ hy w305471 hq⟩

end w439130.E.w999802
