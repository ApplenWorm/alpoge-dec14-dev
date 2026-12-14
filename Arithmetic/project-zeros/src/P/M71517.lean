module
public import P.M53687
public import P.M24607
public import P.M71399
public import P.M49546
public import P.M86764
public import P.M35476
public import P.M60676
public import P.M49757
public import P.M89618
public import P.M05571
public import P.M46468
public import P.M11857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

set_option maxHeartbeats 800000 in
theorem w308158 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z →
    ∀ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, v166931 ℓ D.v565840 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log w716763 / w716763) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨w591178, hC⟩ := w614479 hS 1
  obtain ⟨w593578, hP⟩ := w534964 hS 1
  obtain ⟨w151872, hI⟩ := w216678 hS 1
  obtain ⟨cF, hF⟩ := w347763 hS
  refine ⟨w591178 + w593578 + w151872 + cF + (cF + 2) + 300 * (100 * (w593578 + w151872 + 1)) + 10, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H w181343 lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ w981415 hH w813904 J k ν hν w809222 w602379 w198784 w941235 σ' hσ1 w733617 w246832
    hΛ Z w512847 D w105040 w054985 hDz ℓ q => ?_⟩
  classical
  obtain ⟨w879478, w320978, w597482, w155282, hn, w298823⟩ := w938336.w415417 (by omega) hR hσ1 w813904 w981415 hΛ
  have w213750 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ w320978 hc') hG
  have w079840 : ∀ c' : ℕ, c' ≤ c → w780015 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    w938336.w409104 hc' w879478 w320978 w597482 w181343
  have w907243 : ∀ c' : ℕ, c' ≤ c → w111917 c' sc g := fun c' hc' => w111917.mono hc' hR
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) w809222)
  have w814958 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le w259957 (by norm_num)
  have w971163 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans w259957 w733617)
  have w094699 : 0 ≤ hi := le_trans w971163.le hlh
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w119855 : (1 : ℝ) ≤ H := w181343.w587268
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (w593578 + w151872 + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have w126402 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have w866731 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have w380669 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg w423507 _
  have hKP : 16 * (w593578 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg w151872 : (0 : ℝ) ≤ w151872)]
  have hKI : 16 * (w151872 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg w593578 : (0 : ℝ) ≤ w593578)]
  have w609225 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg w593578 : (0 : ℝ) ≤ w593578),
    (Nat.cast_nonneg w151872 : (0 : ℝ) ≤ w151872)]
  have w592180 : w906566.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log w716763 / w716763))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨w578897, w259957, w814958, hM1, w155282, w879478, w126402, w971163, hlh, w246832, Real.sqrt_nonneg _, w609225⟩
  obtain ⟨err, w908289⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      w906566.w059037 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log w716763 / w716763)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have w664804 := w906566.w032291 w592180
  have w801486 : 0 ≤ err := by
    rw [w908289]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) w664804
  obtain ⟨hS0, hSn⟩ := w652298 sc.n st w971163 hsupp w950397 w181343.le_one
  have w387680 : w249205 sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have w602325 : -(Fintype.card σ * Θ * hi) ≤ w216725 e sc.n st := by
    have h1 := w218912 e sc.n st w971163 w094699 hsupp w181343.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) w094699
    linarith
  obtain ⟨w304306, w984942, w492108⟩ := w720303 e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have w892765 : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have w504687 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 ≤ w249205 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC w591178 le_rfl w sc g (w907243 w591178 (by omega)) (w213750 w591178 (by omega)) e st m l L q₀ N Q H
      (w079840 w591178 (by omega)) J u hu).2.1 Z w512847
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := w176923 w512847
  have htop : B₀.top w.A.tow058570 = w851296 w.A.tow058570 Z := hB₀.top
  have w068227 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := w181343.w118401 α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
    have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log w595136 (le_trans (le_mul_of_one_le_right w595136.le h2) h1)
  have hlc : Real.log (Fintype.card (w502244.Box N)) ≤ Fintype.card σ * Θ :=
    w938336.w388231 N fun α => (w068227 α).trans (hQ α)
  have w193455 : Real.log (Fintype.card (w502244.Box N)) ≤ sc.T ^ 2 := by
    have h1 := w938336.w388231 (Θ := sc.T / 100) N fun α => (w068227 α).trans (w181343.w328857 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans w181343.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have w040945 : w225675 (B₀.top w.A.tow058570) ^ 2 ≤ Real.log (Fintype.card (w502244.Box N)) := by
    have h := w724419 w B₀ Z hB₀ w512847 id
    rw [htop]; exact h
  have w516750 : w225675 (B₀.v480196 w.A.tow058570) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [w108553]; exact w040945.trans hlc
  have w903545 : w225675 (w851296 w.A.tow058570 (w201639 e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (w724419 w B₀ Z hB₀ w512847 (fun b x => b (w716979 e x))).trans hlc
  have w499193 : ∀ v : ℤ, w225675 (w851296 w.A.tow058570 (w938815 e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (w724419 w B₀ Z hB₀ w512847 (fun b π => e.w381272 v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := w878390 w (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z))
  obtain ⟨R₂, hR₂⟩ := w878390 w (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, w791105⟩ := w878390 w (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, w726349⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have w590547 : dist (w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)))
      (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact w791105 R (by omega)
  have w068060 : (w904492.w004295 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [w904492.w004295, Matrix.det_fin_two]
  have w954383 : ∀ u, D.g u 0 0 * w904492.w004295 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * w904492.w004295 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [w105040 u]; simp [w904492.w004295, w320320]
  obtain ⟨w120109, hgi, hzi, w384496, w353677, w110577, w486861⟩ := v973109 D (w904492.w004295 OnePoint.infty) w068060 w954383
    (w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z))) R (w904492.w179018 R _)
  have w855606 : ∀ v : Fin 2, ∃ D' : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = w320320 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine v973109 D (w320320 ((v : ℕ) : ℤ)) (by simp [w320320, Matrix.det_fin_two]) ?_ _ R (w904492.w179018 R _)
    intro u
    rw [w105040 u]
    have h0 := (w941235 u).1
    have h1 := (w941235 u).2
    fin_cases v <;> simp [w320320] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose w385141 w247319 w525928 w666257 hgl w147078 w428503 using w855606
  have w298922 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * w225675 (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * w249205 sc.n st) + err := by
    intro u
    have w621878 := w504687 (ν u) (w198784 u)
    have hnz : w225675 (D.z u) ≤ (σ' : ℝ) * w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := w938336.w491613 w (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z)
      rw [w889675] at h1
      linarith [hDz u]
    rw [w908289]
    exact w906566.w856919 w592180 hS0 w387680 (w603083 _) w621878 (w603083 _) hnz
  have w974735 := hF cF le_rfl w sc g (w907243 cF (by omega)) (w213750 cF (by omega)) e st m l L q₀ N Q H (w079840 cF (by omega))
    lo hi hsupp w950397 hlh Θ hm hQ w981415 w813904 J ν hν w809222 w602379 w198784 (fun u => (w941235 u).1) σ' hσ1 w733617 w246832
    (w298823 cF (by omega)) Z w512847 D w105040 w054985 hDz (0, 1) w298922
  have hh : w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * w249205 sc.n st) -
      2 * k * ((σ' : ℝ) * w216725 e sc.n st) + err := by
    rw [w908289]; exact w906566.w303533 w592180 w380669 w866731 w974735
  have hδ : 2 * w225675 (D.v565840.v892529 (0, 1)) ≤ err := by
    rw [w908289]; exact w906566.w637123 w592180 hS0 w387680 w602325 w380669 w866731 (w603083 _) w974735
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * w249205 sc.n st) + 2 * k * hi * ((σ' : ℝ) * w849750 e sc.n st) - err ≤
      w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 := by
    have w829384 := hI w151872 le_rfl w sc g (w907243 w151872 (by omega)) (w213750 w151872 (by omega)) e st m l L q₀ N Q H
      (w079840 w151872 (by omega)) lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ J ν hν w809222 w602379 w198784 σ' hσ1 w733617 w246832
      (w298823 w151872 (by omega)) Z w512847 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (w941235 u).1 h.symm)
      w120109 (fun u => (hgi u).trans (w105040 u)) (fun u => by rw [hzi u]; exact hDz u) w353677
      (by rw [w110577]; exact w590547.trans w892765)
    rw [pow_one, Int.cast_zero] at w829384
    have w581550 := w938336.w329189 w (w120109.v565840.v892529 (0, 1))
      ((w828377 e (fun α => (J α).tow223076.tow889322) 0 N).Y Z) (a := k * σ') (by positivity)
    have w815067 := w906566.w473436 w592180 w151872 (Nat.cast_nonneg _) hKI (w504687 0 (by simp; linarith)) w581550 w829384
    rw [w908289]; linarith
  have w036682 : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ w199715 : w904492.v999155 w.A.M (k + 1),
      (∀ u : Fin k, w199715.g u.castSucc = D.g u) → (∀ u : Fin k, w199715.z u.castSucc = D.z u) →
      w199715.g (Fin.last k) = w320320 v →
      dist (w199715.z (Fin.last k)) (lo.toNNReal • w851296 w.A.tow058570 (w938815 e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * w249205 sc.n st) - 2 * k * ((σ' : ℝ) * w216725 e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * w750798 e sc.n st) - err ≤ w225675 (w199715.v565840.v892529 (0, 1)) ^ 2 := by
    intro v s w594125 w411156 w401429 w199715 w783857 w100591 w360881 w109798
    have w109850 : ∀ u, s ≠ ν u := fun u h => by
      rcases w411156 with h0 | h0
      · exact (w941235 u).1 (h.symm.trans h0)
      · exact (w941235 u).2 (h.symm.trans h0)
    have w275676 : ∀ u, ν u ≠ v := fun u h => by
      rcases w594125 with h0 | h0
      · exact (w941235 u).1 (h.trans h0)
      · exact (w941235 u).2 (h.trans h0)
    have w944985 : (|s| : ℝ) ≤ H := by
      rcases w411156 with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have w366910 := hP w593578 le_rfl w sc g (w907243 w593578 (by omega)) (w213750 w593578 (by omega)) e st m l L q₀ N Q H
      (w079840 w593578 (by omega)) lo hi hsupp w950397 hlh w716763 w605446 w328243 Θ hm hQ J ν hν w809222 w602379 w198784 σ' hσ1 w733617 w246832
      (w298823 w593578 (by omega)) Z w512847 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s w944985 w109850 v w594125 w275676 w401429 w199715
      (fun u => (w783857 u).trans (w105040 u)) (fun u => by rw [w100591 u]; exact hDz u) w360881 (w109798.trans w892765)
    rw [pow_one] at w366910
    have w581550 := w938336.w329189 w (w199715.v565840.v892529 ((s : ℚ), 1))
      ((w828377 e (fun α => (J α).tow223076.tow889322) s N).Y Z) (a := k * σ') (by positivity)
    have w815067 := w906566.w473436 w592180 w593578 (Nat.cast_nonneg _) hKP (w504687 s w944985) w581550
      (w464261 := -w216725 e sc.n st + lo * w750798 e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : w225675 (w199715.v565840.v892529 ((s : ℚ), 1)) = w225675 (w199715.v565840.v892529 (0, 1)) := by
      rw [w199715.v565840.w693819 hps, w199715.v565840.w693819 w298922]
    rw [← hfeq, w908289]; linarith
  have w573381 : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * w249205 sc.n st) - 2 * k * ((σ' : ℝ) * w216725 e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * w750798 e sc.n st) - err ≤ w225675 ((w385141 v).v565840.v892529 (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact w036682 _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (w385141 0) (w247319 0) (w525928 0) (hgl 0)
        (by rw [w147078 0]; exact hxd 0)
    · exact w036682 _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (w385141 1) (w247319 1) (w525928 1) (hgl 1)
        (by rw [w147078 1]; exact hxd 1)
  have w070316 : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, w604244 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * w225675 (B₀.v480196 w.A.tow058570) ≤ w530770 (D.z u) (B₀.v480196 w.A.tow058570) := by
    intro u
    have hc3 := (hC w591178 le_rfl w sc g (w907243 w591178 (by omega)) (w213750 w591178 (by omega)) e st m l L q₀ N Q H
      (w079840 w591178 (by omega)) J (ν u) (w198784 u)).2.2.1 Z w512847 B₀ hB₀ (w040945.trans w193455)
    rw [pow_one] at hc3
    have h1 := w366186 (B₀.v480196 w.A.tow058570) (D.z u)
      (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : w530770 (B₀.v480196 w.A.tow058570) (D.z u) = w530770 (D.z u) (B₀.v480196 w.A.tow058570) := w044525 _ _
    have e2 : w530770 (B₀.v480196 w.A.tow058570) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) =
        (σ' : ℝ) * w530770 ((w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) (B₀.v480196 w.A.tow058570) := by
      rw [w659468, w044525]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (w603083 (B₀.v480196 w.A.tow058570))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, w604244 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * w225675 (B₀.v480196 w.A.tow058570)) ≤ ∑ u, w530770 (D.z u) (B₀.v480196 w.A.tow058570) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, w604244 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * w225675 (B₀.v480196 w.A.tow058570)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, w604244 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * w225675 (B₀.v480196 w.A.tow058570)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, w530770 (D.z u) (B₀.v480196 w.A.tow058570) := Finset.sum_le_sum fun u _ => w070316 u
  have hb := w906566.w415409 w592180 w492108 (by linarith) (w603083 _) w516750 hsum
  have hny : w225675 (w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z))) ≤
      hi * w225675 (w851296 w.A.tow058570 (w201639 e Z)) + 2 := by
    have h1 := w938336.w491613 w (w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z)))
      (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z))
    rw [w889675, Real.coe_toNNReal _ w094699] at h1
    linarith
  have w286368 := w906566.w096106 w592180 (w603083 _) hny (w603083 _) w903545
  have hxn : ∀ v : Fin 2, w225675 (w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := w938336.w491613 w (w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z))
    rw [w889675, Real.coe_toNNReal _ w971163.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (w603083 (w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)))
    rw [w908289]
    exact w906566.w096106 w592180 (w603083 _) (by linarith [hxd v]) (w603083 _) (w499193 _)
  have w185360 : ∀ v : Fin 2, w.A.w420401 ℓ (w851296 w.A.tow058570 (w201639 e Z)) ⊞₂
      w.A.w420401 ℓ (w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)) = w.A.w420401 ℓ (B₀.top w.A.tow058570) := by
    intro v; rw [htop]; exact w172644 e ℓ ((v : ℕ) : ℤ) Z w512847
  have w502249 : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ w094699, Real.coe_toNNReal _ w971163.le, div_le_iff₀ w971163]; linarith
  have w999028 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w094699
  have w378106 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163.le
  have key := w176474 ℓ (by omega) D w120109 w385141 hgi hzi w384496 w247319 w525928 w666257 (Real.toNNReal_pos.mpr w971163)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using w502249) (fun v : Fin 2 => w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z))
    (w307611 w ℓ B₀) w185360 (le_max_right q (2 * R))
    (fun v : Fin 2 => w904492.w381057 R (lo.toNNReal • w851296 w.A.tow058570 (w938815 e ((v : ℕ) : ℤ) Z)))
    (w904492.w179018 R _) (fun v => w904492.w179018 R _) w353677 w110577 w486861 hgl w147078 w428503 w590547 hxd w801486 hz hh
    (by rw [w999028]; exact hinf) (by intro v; rw [w378106]; exact w573381 v) (by rw [w999028, w908289]; linarith)
    (by rw [w908289]; exact w286368) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (w593578 + w151872 + 1)) ≤ c := by linarith
  have habs := w938336.w124611 (K := 300 * (100 * (w593578 + w151872 + 1))) (a := cF + 2) (c := c) hcc w155282
  push_cast at habs hK
  have w751357 : w906566.w059037 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log w716763 / w716763)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log w716763 / w716763) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * w906566.w059037 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log w716763 / w716763))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) w664804
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * w906566.w059037 k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log w716763 / w716763)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [w908289, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← w751357]
  calc ∑ v : ZMod ℓ, v166931 ℓ D.v565840 v q ≤ ∑ v : ZMod ℓ, v166931 ℓ D.v565840 v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => w275926 ℓ D.v565840 v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end w920300.v307400.w407366
