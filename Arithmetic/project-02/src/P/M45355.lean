import P.M75401

noncomputable section

namespace w439130.w618655

open w893729 w893729.v999155 w532383
open w893729.v425721 (w085440 v887172 w955998)

namespace w307631

section

variable {g J : ℕ} (κ : v190655 g J)

theorem v654092 (j : ℕ) : 0 < κ.m j := by
  unfold v190655.m
  split_ifs <;> omega

theorem w206267 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold v190655.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem w447401 : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold v190655.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem w610615 : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold v190655.α
  push_cast
  field_simp

theorem w687568 : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := w447401 κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast v654092 κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, v190655.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem w717303 : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (v654092 κ i) (w206267 κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (v654092 κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := w610615 κ
  push_cast at h' ⊢
  rw [← h, ← h', v190655.z]
  ring

end

variable {P : Type} [v074912 P] {V : P → Type} (al : w983855) (w097175 : w080159) (tr : w690320) (mm : w450891) (w965897 : w256873)
  {S : P → v088177}

include al mm w965897 in
theorem w138307 {r s M w : P → ℕ} (hr : w733139 r) (hs : w733139 s) (hM : w733139 M) (hw : w733139 w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (v174850 V fun π τ => w085440 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      v174850 V fun π τ => v887172 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (w133511.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      w965897 _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem w740179 {f} {c : P → ℝ} (hf : w540363 V f) (hc : w733139 c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    w540363 V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem w642144 {f} (hS : w733139 S) (hf : w540363 V f) : w540363 V fun π τ => (2 * (S π).g - 2) * f π τ :=
  w740179 tr hf (((w733139.const 2).w284828 (v075571 hS).v508012).w379767 (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, v037641 (V π) (S π)) (hS : w733139 S)

include al w097175 tr hS

theorem w573316 {n : P → ℕ} (hn : w733139 n) :
    w540363 V fun π τ => v798554 τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (w097175.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => v836415 ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (w133511.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : w733139 fun π => (q π : ℕ) := (hn.comp hρ).v558824 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := w133511.fin ((w684822 hS).comp hρ)
  refine (w097175.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => v836415 ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((w133511.fin hq).v078046 (w133511.fin ((w069996 hS).comp hρ))).v227210 ((w133511.fin hq).v078046 (fs.v227210 fs)))
    fun _ _ ρ' w694965 σ => w097175.atom (al.det (hq.comp w694965) fun _ _ w103635 _ j => ?_)).1
  simp only [Matrix.of_apply, v836415, v037641.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm w965897

theorem w943506 {J : P → ℕ} (w513829 : w733139 J) (x : ∀ π, Fin (S π).g × v190655 (S π).g (J π)) :
    w540363 V fun π τ => ((z π).map τ.φ).w150905 (J π) τ.v (x π) := by
  have h1 := w573316 al w097175 tr z hS (w733139.const 1)
  have h2 := w573316 al w097175 tr z hS (w069996 hS)
  have w585370 := w513829.add (w733139.const 1)
  have d {w : P → ℕ} (hw : w733139 w) (A) :=
    (w138307 al mm w965897 (w221223 hS hw) (w684822 hS) (w412504 hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := w398100 al w097175 tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : w540363 V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (w097175.mul (w097175.mul (w097175.mul (w097175.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (w470973 hS) fun π => ((z π).c (x π).1).B)) (d (w485242 hS) fun π => ((z π).c (x π).1).C))
      (d (w992997 hS) fun π => ((z π).c (x π).1).D)) (d (w764756 hS) fun π => ((z π).c (x π).1).E))
  have w915672 : w540363 V fun π τ => v918804 τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (w097175.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have w905775 := tr.smul (c := fun π => (x π).2.α) _ w915672 ((w733139.const 1).w610863 fun π =>
    abs_le.2 ⟨by linarith [(w447401 (x π).2).1], (w447401 _).2⟩) w585370 fun π => ⟨by omega, _, w610615 _⟩
  have w383179 := tr.smul (c := fun π => 3 * (x π).2.z) _ w915672
    (((w733139.const 3).mul (w221223 hS (.const 2))).v508012.w610863 fun π => w687568 _)
    ((w585370.pow (.const 2)).mul w585370.v038148) fun π => ⟨by positivity, w717303 _⟩
  have w550517 := w501014 al w097175 tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) w585370
    fun π => w206267 _
  exact tr.add (tr.add (w642144 tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 w905775)) h2) h1)) w383179)
    (w740179 tr (tr.add c2 w550517) (w563421 hS).v508012 fun π => ⟨(S π).A, by simp⟩)

theorem w766421 {J : P → ℕ} (w513829 : w733139 J) : w540363 V fun π τ => ((z π).map τ.φ).w466720 (J π) τ.v :=
  have d := w221223 hS (w733139.const 2)
  tr.min (w642144 tr hS (w573316 al w097175 tr z hS (w069996 hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).w150905 (J π) τ.v x)
      ((w133511.fin (v075571 hS)).v227210 ((w133511.fin (d.add (.const 1))).v227210
        (((w133511.fin d).v078046 (w133511.fin (w513829.add (.const 1)))).v227210 (w133511.fin (w513829.add (.const 2))))))
      fun _ _ ρ hρ x => w943506 al w097175 tr mm w965897 (fun π => z (ρ π)) (hS.comp hρ) (w513829.comp hρ) x)

end w307631

open w307631 in
theorem w899845 : w360975 := fun al w097175 tr mm w965897 _ _ _ S z _ hS w513829 =>
  tr.sub (tr.add
    (w740179 tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (w766421 al w097175 tr mm w965897 z hS w513829)
      (((v401834 hS).v508012.w284828 ((v401834 hS).v508012.w379767 (.const 1))).v136153 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (w138307 al mm w965897 (w221223 hS (v401834 hS)) (w684822 hS) (w631380 hS) (v401834 hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).w005195).1))
    (tr.log (w138307 al mm w965897 (v075571 hS) (w684822 hS) (w940352 hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end w439130.w618655
