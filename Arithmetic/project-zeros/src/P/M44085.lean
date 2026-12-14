module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M71258
public import P.M42987
public import P.M38826
public import P.M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w850532 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : w131897 → Box N, w369767 Z →
        |w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 - w249205 sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w246440, hb⟩ := w546903 hS (c₁ + 2)
  refine ⟨max w246440 (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z w512847
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.w126749
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have w846707 : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w990578 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', w182151⟩ := w264918 (Box Q) w512847.1
  have hP : w369767 (v908891 B' Z) := w250976.2 ⟨hB', w512847, w182151⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) with hh
  set cc := (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z with hcc
  set F := w851296 w.A.tow058570 B' with hF
  have hV : w369767 (fun o => w961946 (B' o) (Z o)) :=
    v477383.w723595 w876560 (v908891 B' Z) hP
  have w441161 := w710012.w697782 e J u _ hV
  have hcF : w530770 cc F = 0 := (w075432 w182151.symm ((w828377 e (fun α => (J α).tow223076.tow889322) u N).fix Z w512847)).2
  have w009678 : w225675 (cc ⊞₂ F) ^ 2 = w225675 cc ^ 2 + w225675 F ^ 2 := by rw [w909958, hcF]; ring
  have w004599 : w225675 (h ⊞₂ F) ^ 2 = w225675 h ^ 2 + w225675 F ^ 2 + 2 * w530770 h F := w909958 h F
  have w967888 : w530770 F (cc ⊞₂ F) = w225675 F ^ 2 := by
    have h1 := v758105 F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = w225675 cc := by rw [w661912]; exact w809199 F cc
    rw [h2, w009678] at h1; linarith
  have w541181 : w530770 F (h ⊞₂ F) = w225675 F ^ 2 + w530770 h F := by
    have h1 := v758105 F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = w225675 h := by rw [w661912]; exact w809199 F h
    rw [h2, w004599] at h1; linarith
  have w392273 : w225675 F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, w761826 hB'.1, w369767.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have w029106 : 0 ≤ w225675 F := w603083 F
  have w860469 : w225675 F ≤ sc.T := by nlinarith
  have w156420 : ∀ α, w081091 sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := w264918 (ZMod (Q α)) w512847.1
    have h1 := (J α).w099495 w hE
    have h2 := (J α).w847700 w hE
    have h3 : w225675 ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (w603083 _) h2 2
      rw [mul_pow, Real.sq_sqrt w404670.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782))
      have w216720 : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ w857782 (by norm_num))
      have w715732 : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : w249205 sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold w249205
    calc ∑ α, w081091 sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => w156420 α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have w400209 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have w939206 : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have w116903 : 0 ≤ o := by positivity
  have hip : |w530770 h F| ≤ w225675 F * o := by
    have h1 := w366186 F (h ⊞₂ F) (cc ⊞₂ F)
    rw [w541181, w967888] at h1
    have h2 : w225675 F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ w225675 F * o := mul_le_mul_of_nonneg_left hd w029106
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |w225675 (h ⊞₂ F) - w225675 (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 w441161
  have w477409 := abs_le.1 hip
  have w055743 : 0 ≤ w225675 (h ⊞₂ F) := w603083 _
  have ha0 : 0 ≤ w225675 (cc ⊞₂ F) := w603083 _
  have w122121 : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w924906 : w225675 (h ⊞₂ F) ≤ 3 * sc.T := by
    have w038255 : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    have hpo : w225675 F * o ≤ sc.T := by
      have := mul_le_mul w860469 w122121 w116903 (by linarith)
      linarith
    have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
    have : w225675 (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [w004599]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, w477409.2]
    exact (sq_le_sq₀ w055743 (by positivity)).1 this
  have w339460 := abs_le.1 hab
  have hsq : |w225675 (cc ⊞₂ F) ^ 2 - w225675 (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show w225675 (cc ⊞₂ F) ^ 2 - w225675 (h ⊞₂ F) ^ 2 =
      (w225675 (cc ⊞₂ F) - w225675 (h ⊞₂ F)) * (w225675 (cc ⊞₂ F) + w225675 (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |w225675 (cc ⊞₂ F) - w225675 (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |w225675 (cc ⊞₂ F) + w225675 (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [w339460.2, w924906, w122121]
    exact mul_le_mul h1 h2 (abs_nonneg _) w116903
  have w692576 := abs_le.1 hsq
  have w036682 : w225675 cc ^ 2 - w249205 sc.n st =
      (w225675 (cc ⊞₂ F) ^ 2 - w225675 (h ⊞₂ F) ^ 2) + 2 * w530770 h F + (w225675 h ^ 2 - w249205 sc.n st) := by
    rw [w009678, w004599]; ring
  have w029408 : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← w939206]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : w225675 F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right w860469 w116903
  rw [abs_le, w036682]
  constructor <;> linarith [w692576.1, w692576.2, w477409.1, w477409.2, hy.1, hy.2]

end w920300.v307400.w761928
