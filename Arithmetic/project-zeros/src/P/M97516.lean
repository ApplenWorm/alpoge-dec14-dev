module
public import P.M14122
public import P.M52460
public import P.M73266
public import P.M72730

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

set_option maxHeartbeats 800000 in
theorem w156693 : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), w006728 (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' w046811 h₀ : ℝ) (w430135 : ℕ), 0 < ϑ → 12 ≤ w046811 → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈w046811⌉₊ + cG + cS + 20) ≤ w430135 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc : w816080) (h : ℝ), sc.n = n → x ^ w430135 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → w695342 w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → w875043 η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ w046811 →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      w579524 cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      w996456 w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ w046811 ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' w046811 h₀ w430135 w370961 w943180 hh₀ w645461 B
  obtain ⟨x₁, hx₁⟩ := w301885.w142217 CP ϑ w046811 A' h₀ B cG cS w430135 w370961 w943180 hh₀ w645461
  obtain ⟨x₂, hx₂⟩ := w607686.w684526 c₂ CP ϑ w370961
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη w872672 n hxn hnx w sc h hn hT w597482 hTY w881476 hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard w417284 w688451 he₀
    hz hs1 w344415 w556666 w656390
  obtain ⟨hx1, w246520, hn1, w719159, w004267, hb, hc, hB, hcs, w404670, h5, ho, he, w721042, w315701, w015004, hUT, hM, hρ, w882716, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have w245098 := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn w688451 he₀
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w327265 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w180663 : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have w356582 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have w108215 : 0 ≤ Real.log sc.Y := w597482.le
  have w712936 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have w500217 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) w719159
  have w767044 : 0 ≤ h := le_trans (pow_nonneg w404670.le _) w556666.w935568
  have w769472 : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ w143865
    refine le_trans (pow_le_pow_right₀ w246520 (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) w667311 w327265
  have w550616 : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans w245098 w769472
  have w011907 : e₀ + (G + 1) * m ≤ side := by exact_mod_cast w550616
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := w344415
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb w143865
      _ = (n : ℝ) ^ 2 := by ring
  have w506224 : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) w550616
    · exact le_rfl
  obtain ⟨E₁, w371426⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have w706447 : 0 ≤ E₁ := by rw [w371426]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) w712936
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left w500217 (le_max_right CP 0); linarith
  have w052936 : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [w371426]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have w654061 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have w520164 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one w520164]; exact one_le_pow₀ hn1
  have hD : w330231 h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      w330231 h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [w371426]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) w712936
    simp only [w330231]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg w767044 (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := w656390
  obtain ⟨S₁, hS₁⟩ := v568754.mono hD le_rfl le_rfl le_rfl S
  have w726839 : w648824.w974681 sc (w971719 h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have w560602 : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) w011907
  have w531508 : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have w142267 : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ w667311, ← div_mul_eq_mul_div]; exact w417284
    rw [← Real.rpow_natCast_mul w143865, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have w955566 : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) w180663]
  have w595379 : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((w506224 s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have w506672 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have w023742 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have w112723 : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul w143865]; push_cast; exact le_of_eq (by congr 1; ring)
  have w565288 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w205778 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (w506224 s) w667311.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right w344415 w667311.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ w667311.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have w738989 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 w667311.le
    push_cast at hz
    linarith
  have w287185 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have w344235 : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul w344235 hTY w180663 w143865
    linarith
  have w515559 : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have w741384 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left w515559 w143865
    have w033666 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have w049367 : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have w860190 : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) w356582) (mul_nonneg (Nat.cast_nonneg _) w180663)
  have w002634 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) w356582 w143865
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY w180663 w143865
    have w042049 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg w143865 w108215
    linarith
  have w072134 : w332475 w sc h η m 0 (w355499 η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have w087246 : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have w105579 : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) w108215
    linarith
  have w166369 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ w046811 := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) w004267 w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm w560602 w531508 w142267 a7 w955566 w595379 w506672 w706447 w023742 w112723 w565288
    ho w205778 w738989 w287185 w741384 w721042 w049367 w315701 w860190 w002634 w072134 w556666 w166369 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg w706447 (by positivity), ?_, ?_, hρ, ?_, ?_, w882716, hδ η hη w872672, S', hS' w726839⟩
  · rw [w371426] at w706447 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul w143865]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem w448274 : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ w370961 => w607686.w684526 c₂ CP ϑ w370961

end w920300.w665743
