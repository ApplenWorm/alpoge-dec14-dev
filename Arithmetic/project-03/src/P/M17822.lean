module

public import P.M30288
public import P.M86421

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w585881
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ}

theorem w034941 : ∀ᶠ p in w652370, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [w652370, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem w657560 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) w652370 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [w652370, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem w869590 : (w380103 : Filter (ℕ × ℕ)) ≤ w652370 := Ultrafilter.of_le _

theorem w399703 (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) w380103 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (w657560.mono_left w869590)

omit [Fintype ρ] [Fintype κ] in
theorem w603818 {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) (β : κ → ℝ) :
    (s.w232864 β).v225906 Q := hs

theorem w627073 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (v804236 c T n τ) := by
  intro z
  unfold v804236
  split_ifs
  · exact hT.w857491 n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem w332576 [IsEmpty ρ] (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (j : ℕ) (L : ℝ) :
    w926334 φ s I j L = 0 := by simp [w926334]

theorem w762575 {φ ψ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : w926334 φ s I j L ≤ w926334 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [w332576]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.w076350 ψ (w281878 hs hj) _ fun n τ hτ =>
    h _ (w627073 _ (w192760 s j) n τ) hτ

omit [DecidableEq ρ] in
theorem w840232 (s : w911996 w656522 ρ κ) (j : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ =
      ∑ i, w297801 τ i * s.β i - ∑ i, w297801 τ i * w514920 (s.x i) I j := by
  simp [w287727, Fintype.sum_sum_type, w240809, ← sum_sub_distrib, mul_sub, mul_comm]

def w584612 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : w992292 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (w136502 s I E j n τ) - ∑ i, w297801 τ i * w514920 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + w156585 I j)

theorem w565240 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) {j n : ℕ} (L : ℝ) {τ : w992292 E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : w136502 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * β i) ≤ w926334 φ (s.w232864 β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.w259158 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (w240809 (s.w232864 β) I E j) (w158275 s I E j) n τ h
  rw [w840232, ← w617761, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [w584612, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, w297801 τ i * β i - ∑ i, w297801 τ i * w514920 (s.x i) I j)) / _ ≤
    φ.w167355 (w158275 (s.w232864 β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem w614512 (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, w143865⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, w143865, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast w143865)] at hn
  exact hn.le

structure v256876 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : w992292 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : w136502 s I E j n τ ≠ 0
  top : w926334 φ s I j L ≤ Fintype.card ρ * (w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * s.β i + 1 / L)

theorem w750490 [Nonempty ρ] (φ : w315049 (w992292 E)) {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, v256876 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : w992292 E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, w463900⟩ := w614512 (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.v305056 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (w240809 s I E j) (w281878 hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [w840232, ← w617761, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans w463900) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [w584612, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans w463900

structure w239070 (v : Matrix ρ κ ℤ) (τ : w992292 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = w110606 τ r
  col : ∀ i, ∑ r, π r i = w297801 τ i

theorem w070062 {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ} (h : w136502 s I E j n τ ≠ 0) :
    ∃ π, w239070 s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [v804236, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = w315550 s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω w465981 w573381 using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (w465981 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (w465981 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => w573381 m ?_)
    rw [hm.1, hm.2, h0]
  · rw [w110606, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [w297801, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def w236555 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section w236555
variable {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem w239070.w600797 (h : w239070 s.v τ π) (r : ρ) : ∑ i, w236555 π n r i = w110606 τ r / n := by
  simp only [w236555, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem w239070.w882752 (h : w239070 s.v τ π) (i : κ) : ∑ r, w236555 π n r i = w297801 τ i / n := by
  simp only [w236555, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem w239070.w813163 (h : w239070 s.v τ π) :
    w046113 (w236555 π n) = ∑ r, Real.negMulLog (w110606 τ r / n) := by
  simp only [w046113, h.w600797]

theorem w239070.w900024 (h : w239070 s.v τ π) (hn : 0 < n) (h0 : w136502 s I E j n τ ≠ 0) :
    w183432 s.v (w236555 π n) := by
  classical
  refine ⟨fun r i => by unfold w236555; positivity, fun r i w573381 => by simp [w236555, h.supp r i w573381], ?_⟩
  simp only [h.w600797, ← sum_div]
  rw [← Nat.cast_sum, (w784080 h0).2, div_self (by exact_mod_cast hn.ne')]
end w236555

end w357961.v174784.w585881
