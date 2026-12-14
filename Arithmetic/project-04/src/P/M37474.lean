import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X]

private lemma w557297 {m : ℕ} (U : w166840 X m) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma w902939 (hl : v602443) (w651147 : w840507) {m d : ℕ} {U : w166840 X m} {y : X → v506607 (d + 2)}
    {κ : X → ℝ} (hU : U.w169128) (hy : U.w919787 y) (hκ : U.w487496 y κ) (v : ℤ × ℤ × ℤ) :
    U.w021741 (U.v248192 y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.w998366 m X U hU
  have hψ := (w651147 m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have w559697 : ∀ B, U.w026923 B → U.w021741 B := fun B hB => Submodule.subset_span hB
  have w411376 : U.w021741 κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (w559697 _ hc) (Submodule.smul_mem _ _ (w559697 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (w559697 _ hα))
    (Submodule.smul_mem _ _ (w559697 _ hψ))) (Submodule.smul_mem _ _ w411376)

private lemma w731954 (hl : v602443) {m : ℕ} {U V : w166840 X m} {J : X → ℂ} (hU : U.w712291)
    (hUV : U.w575226 V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.v832321 (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.v832321 φ) ∧ ∀ x ∈ V.Ω, v728589 σ x = ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) := by
  obtain ⟨w938110, w579418, C, hC⟩ := hh
  have w654061 : ∀ x, 0 ≤ w142498 (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have w354342 : ∀ x, Real.exp (V.α x) = 1 + w142498 (V.p x) := fun x => by
    unfold w166840.α
    rw [Real.exp_log]
    linarith [w654061 x]
  have w137697 : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← w354342, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have w721131 : ∀ i : Fin m, V.w750543 fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have w029106 : f 0 = h := rfl
  have w596599 : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [w029106]
      nlinarith [w654061 x, sq_nonneg ‖h x‖]
    · rw [w596599, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ w142498 (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w835404 : ∀ i, f i ∈ V.v832321 φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (w137697 x hx)⟩
    · refine Fin.cases w938110 (fun j => ?_) i
      rw [w596599]
      intro O σ' hσ'
      exact (w938110 O σ' hσ').mul (w721131 j O σ' hσ')
    · intro x hx
      refine Fin.cases (w579418 x hx) (fun j => ?_) i
      simp [w596599, w579418 x hx]
  have w855606 := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (w557297 U)).2.2.2.2 φ hφ).2.1 (f i)
    (w835404 i)
  choose σ hσ w567308 using w855606
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have w507174 : ∀ i, σ i x = f i x := fun i => w567308 i hx
  simp only [v728589, w142498, w507174, Fin.sum_univ_succ, w029106, w596599, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma w691961 (hl : v602443) {m : ℕ} {V T : w166840 X m} {J : X → ℂ} (hV : V.w712291)
    (w778637 : V.w575226 T J) {h : X → ℂ} (hh : V.w750543 h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, w759487, -⟩ := hl.w793227 m X V hV.1
  obtain ⟨k, hk, w678711, -⟩ := w778637.2.2.1
  obtain ⟨x₀, hx₀⟩ := w778637.2.1
  rw [w678711] at hx₀ ⊢
  obtain ⟨w342418, w368746⟩ := hx₀
  have w692779 := (w759487 hV.2.isPreconnected h hh hx).1 w342418
  have w860707 : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ w342418
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    w860707.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds w368746)
  obtain ⟨t, ht, w082701⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, w500833, hyV, hy⟩ := mem_closure_iff_nhds.1 w692779 t ht
  exact ⟨y, ⟨hyV, w082701 ⟨w500833, hyV⟩⟩, hy⟩

private lemma w940588 {m l : ℕ} {T : w166840 X m} {h q : X → ℂ} (hh : T.w750543 h) (hq : T.w750543 q)
    (w190203 : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.v832321 ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, w185887⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => w190203 _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x w254762
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (w190203 x w254762)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [w254762, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x w254762
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, w185887, w190203 x₀ hx₀] at this

private lemma w039090 {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have w794512 : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, w794512]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have w316332 : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [w316332, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma w512026 (hl : v602443) {n : ℕ} {V W : w166840 X (n + 1)} (hV : V.w169128) (hW : W.w169128)
    (hp : W.p = V.p) (w976298 : W.Ω ⊆ V.Ω) (w713276 : V.Ω.Nonempty) (w795580 : W.v957260 = V.v957260) {φ : X → ℝ}
    (hφ : V.w021741 φ) : W.w789529 φ = V.w789529 φ := by
  have hpos : 1 ≤ V.v957260 := by
    obtain ⟨x, hx⟩ := w713276
    have hcard := (hl.w793227 (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.v288850 (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.v288850 (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have w000881 : ∀ᶠ L in v094498 n, (W.v532100 L).v838020 φ = (V.v532100 L).v838020 φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L w833823 w676101
    obtain ⟨w634210, w757970, -, -, -, w192243, -, -⟩ := w833823
    obtain ⟨w734784, w749509, -⟩ := w676101
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.v532100 L) w634210).2.2.2.2 φ (w192243 φ hφ)).1
    refine (hl.degree X (W.v532100 L) w734784).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.v532100 L).v288850 s ⊆ (V.v532100 L).v288850 s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨w976298 hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [w166840.v532100, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have w614280 := (hl.w793227 1 X (W.v532100 L) w734784).2.1 s hs
    have hne' : ((W.v532100 L).v288850 s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [w614280, w749509, w795580]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have w127074 : MvPolynomial.eval s (V.v532100 L).Δ ≠ 0 := by
      have h1 := w634210.2.1 z hzV.1
      have h2 : (V.v532100 L).p z = s := hzV.2
      rwa [h2] at h1
    have w599953 := (hl.w793227 1 X (V.v532100 L) w634210).2.1 s w127074
    have heq : (W.v532100 L).v288850 s = (V.v532100 L).v288850 s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [w614280, w599953, w749509, w757970, w795580]) (w634210.2.2.2 s)
    rw [heq]
    exact hac s w127074 hsa
  unfold w166840.w789529
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, w000881] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, w000881] with L h1 h2
    rw [h2]; exact h1

theorem w572398 : w832137 := by
  intro hl w032733 _ hvc w114966 w718680 w000881 w248070 w651147 n d X _ U y κ hD
  obtain ⟨w255646, -, hy, -, hcan⟩ := hD
  have hUs := w255646.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l w308160 hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', w190359⟩ := hbelow
  have w895817 := w902939 hl w651147 hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, w072843, -, htc⟩ := hl.w998366 (n + 1) X U hUs
  have w841654 : ∀ {W : w166840 X (n + 1)} {B}, W.w026923 B → W.w021741 B := fun hB => Submodule.subset_span hB
  have w522339 : U.w021741 ((l : ℝ) • U.v248192 y κ v) := Submodule.smul_mem _ _ w895817
  obtain ⟨w284855, w330308, w257918, -⟩ := hl.change (n + 1) X U V' J' w255646 hUV'
  obtain ⟨σ, hσ, w507174⟩ := w731954 hl w255646 hUV' (htc _ w522339).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ w308160 hσ
  have hφ₀ : U.w021741 (U.v248192 y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ w895817 (Submodule.smul_mem _ _ (w841654 w072843))
  obtain ⟨r, W, hW, w703229⟩ := (w000881 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, v728589 σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * v728589 W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (w703229 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have w713015 : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 w190359
  have w123078 : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (w713015 x₁ hx)
  obtain ⟨k', -, w702747, -⟩ := hUV'.2.2.1
  have w677765 : V'.Ω ⊆ U.Ω := fun x hx => by rw [w702747] at hx; exact hx.1
  have w547309 : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (w677765 w123078)
    have w494859 : v728589 (0 : Fin r → X → ℂ) x₁ = 0 := by simp [v728589, w142498]
    rw [w494859, mul_zero, w507174 x₁ w123078] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + w142498 (V'.p x₁)) := by
      have : 0 ≤ w142498 (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, w093484, w133654, hMb⟩ := w248070 (n + 1) r X U _ W w255646 hφ₀ hW w547309
  have w976946 : U.v248192 y κ v + (c₀ : ℝ) • U.α + U.α = U.v248192 y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [w166840.v248192, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [w976946] at w093484
  refine ⟨V, w093484, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := w093484
  obtain ⟨w036701, w762130, -, -⟩ := hl.change (n + 1) X U V J w255646 hUV
  obtain ⟨T, I, I', w337249, w778637, w321721⟩ := w032733 (n + 1) X U V V' J J' w255646 hUV hUV'
  obtain ⟨w933533, w807514, w405384, -⟩ := hl.change (n + 1) X V T I w036701 w778637
  obtain ⟨-, -, w506537, -⟩ := hl.change (n + 1) X V' T I' w284855 w321721
  obtain ⟨T₂, I₂, -, w859721, w783707, -⟩ := w032733 (n + 1) X V' T T I' I' w284855 w321721 w321721
  obtain ⟨w701075, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ w933533 w783707
  have hsub : ∀ {A B : w166840 X (n + 1)} {K : X → ℂ}, A.w575226 B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have w727364 : T₂.Ω ⊆ T.Ω := hsub w783707
  have w433252 : T.Ω ⊆ V.Ω := hsub w778637
  have w172102 : T.Ω ⊆ V'.Ω := hsub w321721
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have w841965 : V.w026923 V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.w998366 (n + 1) X V w036701.1
    exact h
  have w692752 : T.w021741 φ := Submodule.sub_mem _ (w841654 (w807514 _ w841965))
    (Submodule.smul_mem _ _ (w841654 (w807514 _ (w762130 _ w072843))))
  have w642470 : T.w026923 U.α := w807514 _ (w762130 _ w072843)
  have w381296 : T₂.α = V'.α := by
    funext x
    simp only [w166840.α, w859721]
  have w319595 : V'.w418478 h' := by
    have w929436 : V'.w021741 ((l : ℝ) • U.v248192 y κ v - V'.α) :=
      Submodule.sub_mem _ (w257918 _ w522339) (w841654 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.w998366 (n + 1) X V' w284855.1
        exact h))
    exact ((hl.w329465 (n + 1) X V' w284855.1).2 _ w929436).2.2.1 h' (Or.inr hh')
  have w486139 : T.w418478 h' := w321721.2.2.2.1 h' w319595
  have w085498 : T₂.w418478 h' := w783707.2.2.2.1 h' w486139
  have w257504 : T₂.w418478 hM := w783707.2.2.2.1 _ (w778637.2.2.2.1 _ (hUV.2.2.2.1 _ w133654))
  obtain ⟨x₂, hx₂, w561916⟩ := w691961 hl w284855 w321721 w319595.1 ⟨x₁, w123078, hx₁⟩
  obtain ⟨x₃, hx₃, w668963⟩ := w691961 hl w933533 w783707 w486139.1 ⟨x₂, hx₂, w561916⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have w254762 := w727364 hx
    have hxV := w433252 w254762
    have w074868 := w172102 w254762
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [w507174 x w074868] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ w142498 z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have w860464 : (‖h' x‖ ^ 2 * (1 + w142498 (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + w142498 (U.p x))) ≤
        C * v728589 W x := h1
    have key := w039090 (c := c₀) (a := ‖h' x‖ ^ 2) (s := w142498 (V'.p x)) (u := w142498 (U.p x)) (w := v728589 W x)
      (q := ‖hM x‖ ^ 2) (t := w142498 (V.p x)) w308160 (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) w860464 h2
    convert key using 3
    simp only [hφ, w381296, hc, w166840.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := w940588 w085498.1 w257504.1
    (fun x hx => ((hMb x (w433252 (w727364 hx))).1)) hbound ⟨x₃, hx₃, w668963⟩
  have w814625 : T.w098372 T₂ ((l : ℝ) • φ) := ⟨⟨I₂, w783707⟩, g, hg, hg0⟩
  have w911238 : (0 : ℝ) < l := by exact_mod_cast w308160
  have w332293 := w718680 n X T T₂ φ U.α l (c : ℝ) w933533 w692752 w642470 w911238 w814625
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at w332293
  have hα' : V'.w021741 V'.α := w841654 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.w998366 (n + 1) X V' w284855.1
    exact h)
  have w689979 : T₂.v957260 = V'.v957260 := by
    have e1 := (w114966 n X T₂ w701075).2.1
    have e2 := (w114966 n X V' w284855).2.1
    have w694113 := (hvc n X T T₂ I₂ V'.α w933533 w783707 (w506537 _ hα')).1
    have w033666 := (hvc n X V' T I' V'.α w284855 w321721 hα').1
    rw [w381296] at e1
    exact_mod_cast e1.symm.trans (w694113.trans (w033666.trans e2))
  have w192123 : T₂.w789529 U.α = V'.w789529 U.α :=
    w512026 hl w284855.1 w701075.1 w859721 (w727364.trans w172102) hUV'.2.1 w689979 (w841654 (w330308 _ w072843))
  have w574061 := (hvc n X V T I V.α w036701 w778637 (w841654 w841965)).1
  have w727708 := (w114966 n X V w036701).2.1
  rw [w689979, w192123, w574061, w727708] at w332293
  exact w332293

end w439130.w705092.v262492
