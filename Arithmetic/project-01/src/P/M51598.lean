module

public import P.M38174
public import P.M11308
public import P.M75147

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

variable {g : ℕ}

private def w758816 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem w468262 {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : w935068 g M) :
    w304546 M τ (w + (M : ℂ) • w778996 τ a b) c =
      w758816 M a τ w * w304546 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • w778996 τ a b = w778996 τ (M • a) (M • b) := by
    simp only [w778996, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, w925158 g M τ w _ _ c hτ, w758816, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem w947891 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ContinuousAt (w004090 γ) τ := by
  have hden : Continuous (w105714 γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (w105714 γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (w893077 g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (w105714 γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem w634436 (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      w758816 M a x.1 x.2 := by
  unfold w758816
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem w727564 : w642942 := by
  intro hB hE w922230 w147258 w776756 hInj w513829 hX hC g
  obtain ⟨K, hK, w376090⟩ := w813122 hB hE w922230 w147258 w776756 hInj w513829 g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM w157548 τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨w670117, w846178, s, r⟩ := p
  change w137641 w670117 at hp
  have w889174 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ w157548
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ w157548
  have w239266 : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ w157548
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM w889174
  have w646646 : M ≠ 0 := hM.ne'
  have w623877 : ∀ c, s * w304546 M w670117 0 c = w304546 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [w011706, w200916, w453003, w667951] using this
  have w522194 : ∀ c, r * w304546 M w670117 w846178 c = w304546 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [w011706, w200916] using this
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM w889174 hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [w667951]
    rw [← w623877 c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← w522194 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, w311129⟩ := w376090 M hM hKM w670117 τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, w667951]
      rw [w623877 c]⟩
  obtain ⟨w077609, A, h, w168476, hA, hh, hθ⟩ := hT M hM w239266 w889174 γ hγ hcong
  have w613789 : ∀ τ', w137641 τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (w670117, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (w613789 w670117 hp 0)
  have key : ∀ c, w077609 c = e := by
    intro c
    obtain ⟨c', w789555, w713276⟩ := hC g 2 M w670117 c le_rfl hM w889174 hp
    rw [w168476 c c' w789555, he, eq_div_iff (w613789 w670117 hp 0)]
    simp only [w667951] at w713276
    apply mul_right_cancel₀ w713276
    have := (hθ w670117 hp 0).2 c'
    rw [mulVec_zero, ← w311129] at this
    rw [w623877 c', this]
    ring
  have hθs : ∀ c, w304546 M τ (A w670117 *ᵥ w846178) c =
      h (w670117, w846178) * e / r * w304546 M τ z₀ c := by
    intro c
    have := (hθ w670117 hp w846178).2 c
    rw [← w311129, key c] at this
    rw [this, ← w522194 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A w670117 *ᵥ w846178) hM2 hτ
    ⟨h (w670117, w846178) * e / r, div_ne_zero (mul_ne_zero (w613789 w670117 hp w846178) he0) hr,
      funext fun c => by
        simp only [w352600, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have w313138 : w758816 M a τ z₀ = h (w670117, w846178) * e / r := by
    have h₁ := hθs c₂
    rw [hab, w468262 w646646 hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨w419426, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => w004090 γ q.1 := ⟨_, rfl⟩
  obtain ⟨w001209, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • w778996 (w419426 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, w596599⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * w758816 M a (w419426 q) (w001209 q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | w137641 q.1} with w677583
  have hpS : (w670117, w846178, s, r) ∈ S := hp
  have w177233 : w419426 (w670117, w846178, s, r) = τ := by rw [hfτ, w311129]
  have w569478 : w001209 (w670117, w846178, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← w311129, hab, add_sub_cancel_right]
  have w356495 : fs (w670117, w846178, s, r) = 1 := by
    rw [w596599]
    simp only
    rw [he]
    field_simp [w613789 w670117 hp 0]
  have vr : fr (w670117, w846178, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [w177233, w569478, w313138]
    field_simp [w613789 w670117 hp w846178]
  have w735969 : ContinuousWithinAt w419426 S (w670117, w846178, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (w670117, w846178, s, r)) (w947891 hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have w929975 : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (w670117, w846178, s, r) :=
    (hA w670117 hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have w684624 : ContinuousWithinAt w001209 S (w670117, w846178, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (w670117, w846178, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (w929975.prodMk continuous_snd.fst.continuousWithinAt)
    have w119982 : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => w778996 σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have w866216 : ContinuousWithinAt (fun q => w778996 (w419426 q) a b) S (w670117, w846178, s, r) :=
      w119982.continuousAt.comp_continuousWithinAt w735969
    exact hmul.sub (w866216.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (w670117, w846178, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (w670117, w846178, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (w670117, w846178, s, r))
      (hh (w670117, w (w670117, w846178, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (w670117, w846178, s, r) := by
    rw [w596599]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (w613789 w670117 hp 0) he0)
  have cr : ContinuousWithinAt fr S (w670117, w846178, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((w634436 M a).continuousAt.comp_continuousWithinAt
        (w735969.prodMk w684624))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (w613789 w670117 hp w846178) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (w670117, w846178, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (w670117, w846178, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have w000881 : ∀ᶠ q in 𝓝[S] (w670117, w846178, s, r), (∀ i j, ‖w419426 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖w001209 q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs w356495).and (hball cr vr)))
    · have t₁ : Tendsto w419426 (𝓝[S] (w670117, w846178, s, r)) (𝓝 τ) := w177233 ▸ w735969.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp w684624) (by rw [w569478])
  rw [eventually_nhdsWithin_iff] at w000881
  filter_upwards [w000881] with q hq w569101
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq w569101
  have hsq := w893077 g γ q.1 hγ w569101
  have w556389 : w419426 q = w004090 γ q.1 := by rw [hfτ]
  refine ⟨w419426 q, w001209 q, fs q, fr q, w556389 ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 w569101 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [w011706, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w453003,
      w667951]
    rw [w556389, hc, w596599]
    field_simp [w613789 q.1 w569101 0]
  · have hc := (hθ q.1 w569101 q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = w001209 q + (M : ℂ) • w778996 (w419426 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← w556389, w468262 w646646 (w556389 ▸ hsq.2).1] at hc
    simp only [w011706, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * w304546 M (w419426 q) (w001209 q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (w758816 M a (w419426 q) (w001209 q) * w304546 M (w419426 q) (w001209 q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * w304546 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * w304546 M q.1 q.2.1 c := by
          field_simp [w613789 q.1 w569101 q.2.1]

end w439130.w611278

