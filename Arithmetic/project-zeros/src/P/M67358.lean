module

public import P.M79177
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w576089

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

theorem swap (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
      D.z (Fin.last k) = w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) →
    ∃ D' : w904492.v999155 w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.w152852 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨w870404, w673175⟩ := w947691.w001477 hS c₁
  refine ⟨max w870404 (max c₁ 30), ?_⟩
  intro c hc w sc g w106278 w568790 Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ w391041 hCS J k ν hk hν σ' hσ' hi w224711 hhi R
    hR1 w804568 w043364 B' Z w182151 D w054985 hDz w084955
  have hc1 : w870404 ≤ c := le_trans (le_max_left _ _) hc
  have w977276 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w105879 : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w106278.2.2.2.1
  have w221740 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ w568790
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have w191041 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ w857782 w977276) (le_trans w221740 (le_self_pow₀ w417284 (by norm_num)))
  have w967419 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ w857782 w105879) w221740
  have w669503 : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) w191041
  have w116903 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have w122121 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w982856 : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w417284)
  have w313674 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have w463983 : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have w435702 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have w802658 : 0 ≤ hi := le_trans w463983 w224711
  have w174783 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have w009056 : (k : ℝ) ≤ sc.G := le_trans hk (le_trans w313674 w743664)
  have w293437 : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul w009056 w174783 w463983 (by linarith)
      _ = sc.G ^ 3 := by ring
  have w307818 : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w802658
  obtain ⟨w213914, w336062, w987637⟩ := w250976.mp w182151
  have hfo : ∀ {M : σ → ℕ} (V : w131897 → Box M), w704569 (w201639 e V) V := fun V ω ω' h => by
    show (fun x => V ω (w716979 e x)) = (fun x => V ω' (w716979 e x))
    rw [h]
  have hind : Indep (w201639 e Z) (w201639 e B') := w987637.symm.mono (hfo Z) (hfo B')
  have w781018 : Fintype.card (Pl ⊕ w776805) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have w093369 : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : w131897 → Box M, Loc V → H (w201639 e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (w201639 e V) := hV.w966344 (hfo V)
    refine le_trans (w883580.w340130 hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have w463900 : ∀ x : Pl ⊕ w776805, Real.log (M (w716979 e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => w463900 x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have w780043 : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ Fintype.card σ := by exact_mod_cast w781018
      linarith
    have w404670 : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ w776805) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right w780043 w404670
      _ ≤ sc.T ^ 2 := by nlinarith
  have w587115 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w068227 : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.w118401 α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right w595136.le (one_le_pow₀ w857782)
      linarith
    exact le_trans (Real.log_le_log w595136 w068227) (hCS.w328857 α)
  obtain ⟨hsum, w638245⟩ := w947691.w381262 w (w201639 e Z) (w201639 e B') hind.1 hind.2.1 hind hT w967419
    (w093369 w587115 Z w336062.1) (w093369 hCS.w328857 B' w213914.1) hi.toNNReal (by rw [hti]; exact w307818)
  have w486861 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right w802658 w982856
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) w802658
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul w435702 (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) w463983
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have w537465 : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨w174531, w320552, w713426, w964697, w712677, w052591⟩ := w947691.w735753 w638245 w537465 w486861
  rw [hti] at w964697 w712677 w052591
  rw [← hsum] at w712677 w052591
  have w371892 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right w463983 w394784
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right w463983 w122121
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, w904492.w327685 z R ∧ w.A.w152852 z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have w890316 := w673175 c hc1 w sc g w106278 w568790 e st m l L q₀ N Q w391041 hCS J (ν u) (hν u) (v908891 B' Z) w182151
    obtain ⟨z, hzI, w191572, w201816, w775185, w884877⟩ := w947691.w735753 w890316 hσ' w371892
    refine ⟨z, hzI, w191572, ?_, w775185, ?_⟩
    · exact le_trans w201816 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) w116903
      linarith
  choose w733844 hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) w174531 w733844 v with hz'
  have w147078 : z' (Fin.last k) = w174531 := by simp [hz']
  have w100591 : ∀ u : Fin k, z' u.castSucc = w733844 u := fun u => by simp [hz']
  have hint : ∀ v, w904492.w327685 (z' v) (D.R v) := by
    intro v
    rw [w054985 v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [w147078]; exact w320552
    · rw [w100591]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.w560302, z', D.R, hint⟩, rfl, w054985, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.w152852 (z' (Fin.last k))
      rw [w147078]; exact w713426
    · show w.A.w152852 (z' u.castSucc)
      rw [w100591]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [w147078]
      exact le_trans w964697 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [w100591]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [w100591]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [w147078]
    have h := mul_le_mul_of_nonneg_left w669503 w802658
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [w147078, w084955, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left w669503 w802658
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) w116903
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [w100591]; exact (hzf u).2.2.2.2

end w920300.v307400.w576089
