module
public import P.M93821
public import P.M10275
public import P.M02497
public import P.M92790
public import P.M30320
public import P.M26956

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

theorem w903597 {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (w767044 : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have w846707 : 0 < t := by linarith
  have w038255 : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w038255)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ w846707.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq w846707.le
  have w800729 := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have w660186 : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he w800729
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have w432456 : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem w513157 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : w816080) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.w514595 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → w111917 c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      w152899 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      v477383.w623087 (w828377 e (fun α => (J α).tow223076.tow889322) u N)
        (w828377 e (fun α => (J₂ α).tow223076.tow889322) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨w144888, hcu⟩ := w967668.w164263 hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := w967668.w307238 hS (2 * c₁ + 3)
  refine ⟨max w144888 cf, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ w797581 w328243 Z w512847
  have w133829 : w144888 ≤ c := le_trans (le_max_left _ _) hc
  have w422427 : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', w987637⟩ := w264918 (Box Q) w512847.1
  have w182151 : w369767 (v908891 B' Z) := w250976.2 ⟨hB', w512847, w987637⟩
  obtain ⟨D, hD, w273649⟩ := w264918 (Box Q₂) w182151.1
  have w238492 : w369767 (v908891 D (v908891 B' Z)) := w250976.2 ⟨hD, w182151, w273649⟩
  have hU : w369767 fun o => (B' o, Z o, D o) :=
    w369767.comp w238492 (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (w546029
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have w386993 : w369767 (v908891 (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨w975661, -, hind⟩ := w250976.1 (w369767.w153800 w238492 (fun p => ι p.1))
    exact w250976.2 ⟨w975661, w512847, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have w497338 : (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z =
      w831599 Z ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
        w851296 w.A.tow058570 B') := by
    rw [w828377, w889322.w636330 _ B' Z w182151]
    show w831599 Z ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => B' o) = _
    rw [one_smul]
  have w001174 : (w828377 e (fun α => (J₂ α).tow223076.tow889322) u N).Y Z =
      w831599 Z ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).Y (fun o => w961946 (D o + ι (B' o)) (Z o)) ⊞₂
        w851296 w.A.tow058570 (fun o => D o + ι (B' o))) := by
    rw [w828377, w889322.w636330 _ _ Z w386993]
    show w831599 Z ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).Y (fun o => w961946 (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : w369767 fun o => w961946 (B' o) (Z o) := w369767.comp w182151 w876560
  have hX₂ : w369767 fun o => w961946 (D o + ι (B' o)) (Z o) := w369767.comp w386993 w876560
  have w741467 := v050344.mono ((w479061 e (fun α => (J α).tow223076.tow889322) u).fix _ hX₁)
    (Z' := v908891 B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have w238949 := v050344.mono ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).fix _ hX₂)
    (Z' := v908891 (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c w133829 w sc g hR hG e st m l L q₀ N Q H w181343 J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max w144888 cf) (le_max_left _ _) hR₂ hQ₂ w797581 w328243 B' Z D hU
  have hip := hcf c w422427 w sc g hR hG e st m l L q₀ N Q H w181343 J u hu B' Z w182151
  have hs := w920300.v476208.w037057 w.A hU ι ((w479061 e (fun α => (J α).tow223076.tow889322) u).mean _ hX₁) w741467
    ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).mean _ hX₂) w238949 hd hip
  have w523757 := w787148.w706978 w512847
  have w252779 := w787148.w706978 hB'
  have w081924 := w787148.w679795 w181343 w512847 hB'
  have w595136 : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have w307765 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [w497338, w001174]
  refine hs.2.1.trans (w903597 c₁ sc.w487912 ?_ ?_ le_rfl le_rfl)
  · rw [w252779]; exact w307765
  · rw [w523757] at w081924; linarith

end w920300.v307400
