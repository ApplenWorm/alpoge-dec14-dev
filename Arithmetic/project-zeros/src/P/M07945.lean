module

public import P.M97304
public import P.M48164
public import P.M10503
public import P.M75976
public import P.M11096
public import P.M68543
public import P.M51747
public import P.M36316
public import P.M54203
public import P.M45275
public import P.M10057
public import P.M81948

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383
open w920300.v173046.w811983 w920300.v173046.w849858

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def w040076 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : w228079 r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def w782227 {sc : w816080} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (g α)) :
    w889322 w (∀ α, ZMod (Q α)) :=
  w889322.v361912 fun α => w889322.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).tow223076.tow889322

def w720366 (P : Nat.Primes) (n : ℕ) (a : Φ → w228079 r) (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : v617641) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then w381257 Finset.univ fun φ => w497057 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem w671825 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α))
    (hst : ∀ α, w849085 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    v359527.v922859 sc (sc.τ / sc.T) (v493246 Q' v ρ₀ (w782227 ρ₀ J))
      (fun P E => w720366 P sc.n (w040076 ρ₀ g) E v) (w648824.v670591 sc 5) := by
  show v359527.v922859 sc (sc.τ / sc.T) (v493246 Q' v ρ₀ (w122678 ρ₀ J))
    (fun P E => w334957 P sc.n (w210353 ρ₀ g) E v) (w648824.v670591 sc 5)
  obtain ⟨w327293, w166399, w337467, hB, w301124⟩ := w714137 w890153
  have w634409 : 0 ≤ w648824.v670591 sc 5 := by rw [w337467]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ w648824.v670591 sc 3 := by rw [w166399]; exact (Real.exp_pos _).le
  have w531659 : w648824.v670591 sc 5 / 2 + w648824.v670591 sc 5 / 8 ≤ w648824.v670591 sc 5 := by linarith only [w634409]
  intro X hX
  obtain ⟨w673151, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, w596523⟩ := w264918 (∀ α, ZMod (Q α)) hX.1
  obtain ⟨w939974, w167078⟩ := hA₁.1
  have h₁ : w369767 (v908891 X A₁) := w250976.2 ⟨hX, hA₁, w596523.symm⟩
  have hI : DependsOn (v908891 X A₁) ((w673151 ∪ w939974 : Finset v642603) : Set v642603) :=
    w063112.w020749 hIX w167078
  obtain ⟨A₂, I₁, hd, hA₂, w321708⟩ := w945056 (∀ α, ZMod (Q α)) (w673151 ∪ w939974)
  have hI₁ : DependsOn A₂ (I₁ : Set v642603) := w063112.w963161 w321708
  have h₂ : w369767 (v908891 X A₂) :=
    w250976.2 ⟨hX, hA₂, w188743 hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := w721785.w481112 w890153 v w573381 ρ₀ hρ J hst hg hQ hQ' w463900 hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := w519231.w352704 w890153 v w573381 ρ₀ hρ J hst hg hQ hQ' w463900 hnm X A₁ h₁
  have w489992 := w689896.w685442 v ρ₀ (w122678 ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have w716003 := (v493246 Q' v ρ₀ (w122678 ρ₀ J)).fix X hX
  generalize (v493246 Q' v ρ₀ (w122678 ρ₀ J)).Y X = z at w489992 w716003 ⊢
  generalize w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₁) = y₁ at w489992 hG hPa
  generalize w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₂) = y₂ at w489992 hG
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hG hPa) w531659 ?_
  rintro P w572634 ⟨w282145, w609873⟩ E hE w669738
  beta_reduce
  have w328243 := w282145 E hE w669738
  have hpa := w609873 E hE w669738
  have hpr := w020009.w821919 (w := w) w890153 v w573381 ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P w572634 E hE w669738
  obtain ⟨w147913, w773064, hip⟩ :=
    w863757.w370448 (w := w) w890153 v w573381 ρ₀ hρ hst hg hQ' w463900 hnm X A₁ h₁ P w572634 E hE w669738
  clear w282145 w609873 hG hPa
  generalize w334957 (w := w) P sc.n (w210353 ρ₀ g) E v = t at hpa hpr w147913 hip ⊢
  generalize w922794 (w := w) P ρ₀ A₁ = w563048 at w328243 hpa hpr w773064 hip
  have w254702 : ∀ u, w225675 ((w.core P).v133105 u) = w225675 u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).w272226, (w.core P).w188693.dist_eq]
  have hm0 : 0 ≤ w225675 w563048 := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have w614121 : 0 ≤ w225675 ((w.core P).v133105 t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have w694083 : v050344 X (w.A.w420401 P z) := fun g hg => by rw [← w484024, w716003 g hg]
  have hp : dist (w831599 X ((w.core P).v133105 (t ⊞₂ w563048))) ((w.core P).v133105 t) ≤ w648824.v670591 sc 3 := by
    rw [← w857538 (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ w225675 w563048 + 3 * w648824.v670591 sc 3 :=
    w189161 dist_nonneg dist_nonneg hm0 hε0 w328243 w489992
  have hx : dist ((w.core P).v133105 (t ⊞₂ w563048)) (w.A.w420401 P z) ≤ w225675 w563048 + 4 * w648824.v670591 sc 3 := by
    have h1 := dist_triangle ((w.core P).v133105 (t ⊞₂ w563048)) (w.A.w420401 P y₁) (w.A.w420401 P z)
    have h2 : dist ((w.core P).v133105 (t ⊞₂ w563048)) (w.A.w420401 P y₁) ≤ w648824.v670591 sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (w586893 P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : w225675 ((w.core P).v133105 t) ^ 2 + w225675 w563048 ^ 2 - 2 * w648824.v670591 sc 3 * w225675 w563048 ≤
      w225675 ((w.core P).v133105 (t ⊞₂ w563048)) ^ 2 := by
    rw [w254702, w254702, w909958]
    linarith only [hip]
  have w005232 := w759441.w327796 w694083 hε0 w301124 hm0 hp hx hxn
  have w036682 := w787911 w327293 w166399 w337467 hm0 w614121 (hB ▸ w773064) (by rw [w254702, ← hB]; exact w147913)
  exact w865629 dist_nonneg w634409 (w005232.trans w036682)

theorem w341179 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (w463900 : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    w790130 (w889322.smul c (v493246 Q' v ρ₀ (w782227 ρ₀ J))) (sc.G ^ 2) (w648824.v670591 sc 5) := by
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w798747
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with w112074
  have ha0 : 0 < a := Real.rpow_pos_of_pos w404670 _
  have w404379 : a ^ 1000 = sc.T := by
    rw [w112074, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [w112074, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w837709 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [w404379, ← pow_mul] at h
    exact absurd w798747 (not_le.2 h)
  have w350689 : 1 ≤ a := le_trans (by norm_num) w837709
  have w743664 : a ^ 1000 ≤ sc.G := by rw [w404379]; exact sc.w935568
  have hc0 : (0 : ℝ) ≤ c := c.2
  have w401770 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w694965 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨w201026, w547519⟩ := w466229 (K := (r : ℝ) + ρ₀) w837709 w743664 (by positivity) hr0 (by linarith) w694965
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have w417284 : 1 ≤ sc.G := le_trans (one_le_pow₀ w350689) w743664
  have w754179 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) w837709 10
  have w934358 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left w417284 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans w754179 w934358)
  have w962639 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := w852047 ((S₁ ^ 9) ^ 140)
  have w080981 : w142918 (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { w414919 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ w962639 (by norm_num)))
      w890057 := hS1
      w163366 := le_self_pow₀ w962639 (by norm_num)
      w252365 := pow_le_pow_right₀ w962639 (by norm_num)
      w458423 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) w934358
      w922889 := inv_le_one_of_one_le₀ (one_le_pow₀ w350689)
      w644784 := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := w463900 α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have w575374 := w920300.v173046.w513167.w955490 w890153 ρ₀ w694965 J hnm
  rw [hb] at w575374
  have w794159 : v477383.v542217 (w782227 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := w575374
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ w350689 (by norm_num)) w934358
  have w775088 := w080899 (q' := Q') w080981 v ρ₀ (by linarith) w350689 haS hH w201026 w547519 w794159
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one w962639
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have w836543 : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← w404379, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w350689 (by norm_num))
  have w639332 : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le w350689
    have h2 := mul_le_mul_of_nonneg_right w639332 hε0.le
    linarith
  have w032394 : (a ^ 5)⁻¹ ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [← w404379, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le w350689
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have w773225 : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ w350689 (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 w773225
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have w206190 : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ w350689 (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, w590547⟩ := w775088 X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left w201026 hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right w206190 (le_trans zero_le_one w417284)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (v493246 Q' v ρ₀ (w782227 ρ₀ J)).Y X) ≤ w648824.v670591 sc 5
    rw [w903466.v039638]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (w590547.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ w648824.v670591 sc 5 := w032394

end w920300.v173046
