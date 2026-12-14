import P.M52350

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w164370 (T : v483322) (h2 : w671344) : w000803 fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ v142819 X β 2, ∀ a, β (v908891 X b (u a) η) ≤ Real.exp (v798554 (v115716 β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (v115716 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.w238191 Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have w560602 := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at w560602

def w531154 : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : w753444 L) (M : w289150 Ω F S) (P : Finset S.w931005) (w : Ω) (θ : ℝ), 0 ≤ θ → w887255 X β M →
  S.w252693 → P ⊆ S.w076362 → (∀ γ ∈ P, S.w278090 γ ∉ P) → (∀ γ ∈ P, M.w698470 β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) → (∀ η ∈ w036506 X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    w740853 X β M P ∧ drop (v386819 β (w036506 X β M P w))
      (v386819 β (w036506 X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + v798554 (v115716 β) b u r - v798554 (v115716 β) b u 1

theorem w485540 (T : v483322) (hL : w638417) (hc : w050331) (hd : w224883) : w531154 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.v259673 := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : w740853 X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : w036506 X β.1 M P w = w717762 X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem w281196 (T : v483322) (h2 : w671344) (hd : w531154) : w112670 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.w537204.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.w537204.w050415 L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (v115716 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ w164370 T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * w236986 Ω F - 2 := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem w805811 (T : v483322) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : v782116 X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : w623087 (v115716 β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.w475112 k K X s b hb (v115716 β) (fun _ => NNReal.coe_nonneg _) (by simp [v115716]) (by simp [v115716]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => v115716 β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show w482155 (v115716 β) X b w 0 = 0 by simpa [v115716] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem w437879 {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + w553964 x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, w553964, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem w819835 (T : v483322) (w222759 : w020313) (hb : w638648) (hm : w338152) (hs : w199237) (hS : Span) (hu : w168252)
    (h2 : w671344) (h4 : w816080) (h5 : v388836) (hd : w531154) : w427034 := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b w751357 rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * w236986 Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (w236986 Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = v918804 (v115716 β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < w553964 (β.1 c) ∧ w553964 (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := w267866.v607117 hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have w915672 : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp w915672).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt w915672).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → w553964 x < w553964 y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((w240364 hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, w450000, w456038, w475049⟩ := mid δ (δ + η) (by linarith)
  have w303567 : β.1 κ ≤ 1 := ((w607921 w450000).mp (hδ.trans_lt w456038)).le
  have w824431 : β.1 κ * Real.exp δ ≤ 1 :=
    ((w437879 w450000 ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b w751357 w _ (G w) δ κ
    (by simp at hw; omega) w824431 (hc.w305471 w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have w283160 := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (w607921 m0).mpr hE.small.2
  have w253539 : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', w450000, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = w553964 (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have w223984 : y = n * w553964 (β.1 κ) + 2 * w553964 (β.1 μ) := by
    rw [hy, w309752 (pow_ne_zero _ w450000) (pow_ne_zero _ m0), w814998, w814998]
    rfl
  have y2 : 0 ≤ y := w223984 ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans w456038.le)) (by linarith)
  have pl := w164370 T h2 L Ω F t₀ hB X β hg s b w751357 r u
  have x1 := le_max_left θ (v798554 (v115716 β.1) b u 1 - α * τ)
  have w838305 := le_max_right θ (v798554 (v115716 β.1) b u 1 - α * τ)
  have w862646 : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, w042049, w182631⟩ : ∃ (P : Finset S.w931005) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.w698470 β.1 γ w) ∧
      (∀ φ ∈ w036506 X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (v798554 (v115716 β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, w553964 (β.1 w) ^ 2 / M.v725453 γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = w553964 (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.w093986 E hE.w755921
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.v725453 γ = w553964 (β.1 (c γ)) := fun γ h => congrArg w553964 (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := w805811 T w751357 (hc.w305471 32 (by simp))
    have hν' : ν ≤ dim (w236986 Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, w067722 (v115716 β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) w824431)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := w885941 w222759 hl (w283160 32).2.2.1 ((w283160 2).2.2.2 30)
      (fun γ h => (w607921 (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν w303567 hE.small.2.le hm'
      (hn ▸ lt w253539 q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, w579066, w247127, w187560⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at w247127
    have w850106 := (w607921 w579066).mp w247127.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have w570428 : ∀ i : Fin ν, m i * (τ - y) ≤ M.v725453 (σ i) := fun i => by
      have := (w240364 (pow_ne_zero _ q0) (mul_ne_zero w253539 (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [w309752 w253539 (c0 _ (σ2 i).1), w814998, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨w850106, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt w579066 (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, w570428 i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (w283160 2).2.2.1 sub e (fun γ h => (e1 γ h).trans w850106.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have w451517 := w134866.v049081 w303567 (2 * dim (w236986 Ω F) 2)
      have w207706 := (w283160 2).2.2.1 (w872667 w451517 (w173369 f1))
      have s2 := (sc 2 (by simp)).1
      have w802905 := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ w303567 (w134866.v049081 hE.small.2.le 2) (by simp) sc
        ((w283160 2).2.2.2 30) w207706 fun z hz => by
        obtain ⟨f, u1, w780697, w991243⟩ := hu L Ω F t₀ hB hg X β S M hM hE.w093986 E hE.w755921
          (.range fun j : Fin (dim (w236986 Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (w283160 2).2.2.1 (w872667 (by simp) (w173369 (s2 j)))]) _ w207706
          (fun γ hγ => by
            have z0 : ∀ a ∈ v142819 X β.1 2, w360801 M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, w551830, ?_⟩
              rw [sub_zero, z0 _ w207706, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' w451517).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans w850106.le)).mp (e2 γ h))))
            obtain ⟨j, w630743, w367541⟩ := σ3 γ hγ (by simpa using h)
            have w030712 := (pow_pos (pos_iff_ne_zero.mpr w450000) _).trans_le w367541
            have w437510 : β.1 (κ ^ (2 * dim (w236986 Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              w134866.v815630 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ w367541 zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, w872667 w437510 (w173369 (a := κ • G 2 j) ⟨j, by simp [w630743]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (w283160 2).2.2.1 (w952185 (w173369 w207706) (w872667 (by rwa [β.1.map_neg]) (w173369 (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp w030712.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact w952185 (w652686 (fun _ h => w173369 (.inl h)) (sp f u1 w780697))
          (w872667 (w134866.v049081 hE.small.2.le 2) (w652686 (fun _ h => w173369 (.inr h)) w991243))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ w207706.1)] at w802905
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (w437879 w253539 _ _).mpr (le_trans ?_ (w802905.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' w303567
          (show 4 + 2 * dim (w236986 Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((w437879 w579066 _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [w247127.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ w247127.1.le w187560.le 2) (by positivity) (w570428 i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b w751357 r u ξ S M P w _ (by linarith) hM hE.w093986 (p1.trans hE.w755921.1)
    (fun γ h h' => (hE.w755921.2 γ (hE.w755921.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ w042049
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have w501625 : y ≤ n * (δ + η) + 2 * η := w223984 ▸ add_le_add (mul_le_mul_of_nonneg_left w475049.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left w501625 g2.le]

end w439130.w893729.Loc
