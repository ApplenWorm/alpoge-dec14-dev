import P.M08948
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w197376 (w367541 : w468798.w153466) (γ : w467740 g) {v : w541248 g} (w573381 : v ∈ w624951 g) : sym (w177209 γ v) = v089970 γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (w367541 g).2.2.2 γ v w573381
  rw [← fromBlocks_toBlocks (w154094 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem w647973 : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem w674167 {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : w046834 K c lam) (hc : c ≤ c') : w046834 K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem w616716 {τ : w300491 g} {Y Y' : ℝ} (h : v721114 τ Y) (hY : Y ≤ Y') : v721114 τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem w226910 {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → p i l)
    (h' : ∀ i, ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → p' i l) :
    ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b w747348 w583709 w462446 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (w747348 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (w583709 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), w462446 i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem w281695 : w807955 := by
  intro w367541 _ w535883 w261492 w705567 g c₀ d _
  obtain ⟨c1, h1⟩ := w535883 g c₀
  obtain ⟨c2, h2⟩ := w261492 g c₀
  obtain ⟨w915672, h3⟩ := w705567 g c₀
  refine ⟨(c1 + 2) * (c2 + w915672) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 => ?_⟩
  obtain ⟨r, y, n, β, w443008, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379
  refine ⟨r, y, n, β, w443008, T, hP, fun s hs 𝔥 N v K κ w747348 w583709 w462446 => ?_⟩
  by_cases w387345 : v721114 (sym (w701003 false s.2.1)) (X ^ ((c1 + 2) * (c2 + w915672) + 2))
  · exact Or.inl w387345
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w537358 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + w915672, ¬ v721114 (sym (w701003 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => w387345 (w616716 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ w537358 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ w537358 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + w915672, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + w915672))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ w537358) hc))
  have hN := w462446.trans (Real.exp_le_exp.2 hXY)
  have w313712 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + w915672))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((w226910 (B := (X + K) ^ ((c1 + 2) * (c2 + w915672))) _ _ (fun i => ?_) fun i => ?_).imp
    fun w219439 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, w977758 (fun u => w701003 false (β i u).1) b ∧ w977758 (fun u => w701003 true (β i u).1) (w177209 (κ i) b)
    swap
    · exact ⟨1, one_pos, w313712, fun _ _ _ h => absurd h hb⟩
    by_cases w713276 : w701003 true s.2.1 = w177209 (κ i) (w701003 false s.2.1)
    · exact ⟨1, one_pos, w313712, fun _ _ _ _ h => absurd w713276 h⟩
    obtain ⟨b, l1, w079641⟩ := hb
    have hk := w197376 w367541 (κ i) l1.1
    obtain ⟨w219439, n1, w570428, w074350⟩ := (h2 Γ ρ (w869194 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ w747348 w583709 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (w701003 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (w647973.tendsto _).comp l1.2
          · rw [← hk]
            exact (w647973.tendsto _).comp w079641.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.w059037 i).2 (t * I) (by simpa [v017302] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ w079641)
      fun h => w713276 (((w367541 g).2.1 _).1.symm.trans (congrArg w074208 h))).resolve_left (hno _ (by omega))
    exact ⟨w219439, n1, w570428.trans (hB _ (by omega)), fun l hl hd _ _ v' => w674167 (w074350 l hl hd v') (by nlinarith)⟩
  · by_cases w713276 : ρ false (T i) = 1
    · exact ⟨1, one_pos, w313712, fun _ _ _ h => absurd w713276 h⟩
    obtain ⟨w219439, n1, w570428, w074350⟩ := (h3 Γ ρ (w869194 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ w747348 w583709 hN (hE i false).1
      w713276 (hP.w317477 i false).1 (hP.w317477 i false).2).resolve_left (hno _ (by omega))
    exact ⟨w219439, n1, w570428.trans (hB _ (by omega)), fun l hl hd _ => w674167 (w074350 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + w915672)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + w915672))) := by gcongr <;> linarith
      _ = _ := by ring

end w810138.w527224
