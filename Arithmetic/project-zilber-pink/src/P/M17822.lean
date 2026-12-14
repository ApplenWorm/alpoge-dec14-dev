module

public import P.M30288
public import P.M86421
import P.M96105
import P.M63383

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

theorem w657560 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) w652370 atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem w869590 : (w380103 : Filter (ℕ × ℕ)) ≤ w652370 := Ultrafilter.of_le _

theorem w399703 (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) w380103 (𝓝 0) :=
  tendsto_const_nhds.div_atTop (w657560.mono_left w869590)

omit [Fintype ρ] [Fintype κ] in
theorem w603818 {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) (β : κ → ℝ) :
    (s.w232864 β).v225906 Q := hs

theorem w627073 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (v804236 c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold v804236; split_ifs
  exacts [⟨∏ i, f i, by simp [w857491, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem w332576 [IsEmpty ρ] (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (j : ℕ)
    (L : ℝ) : w926334 φ s I j L = 0 := by
  simp [w926334]

theorem w762575 {φ ψ : w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop}
    (hs : s.v225906 Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : w926334 φ s I j L ≤ w926334 ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [w926334]
  unfold w926334
  gcongr
  exact φ.w076350 ψ (w281878 hs hj) _ fun n τ hp =>
    h _ (w627073 _ (w192760 s j) n τ) hp

omit [DecidableEq ρ] in
theorem w840232 (s : w911996 w656522 ρ κ) (j : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ =
      ∑ i, w297801 τ i * s.β i - ∑ i, w297801 τ i * w514920 (s.x i) I j := by
  simp [w287727, w240809, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def w584612 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : w992292 E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (w136502 s I E j n τ) - ∑ i, w297801 τ i * w514920 (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + w156585 I j)

theorem w565240 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) {j n : ℕ} (L : ℝ)
    {τ : w992292 E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * β i) ≤
      w926334 φ (s.w232864 β) I j L := by
  replace h : w136502 (s.w232864 β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (w584612 φ (s.w232864 β) I j L n τ +
    ∑ i, (w297801 τ i : ℝ) / n * (s.w232864 β).β i) ≤ _
  generalize s.w232864 β = t at h ⊢
  have key := φ.w259158 _ (w240809 t I E j) _ n τ h
  rw [w840232] at key
  unfold w926334 w584612
  rw [w617761]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure v256876 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (I : Finset w656522) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : w992292 E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : w136502 s I E j n τ ≠ 0
  top : w926334 φ s I j L ≤
    Fintype.card ρ * (w584612 φ s I j L n τ + ∑ i, w297801 τ i / n * s.β i + 1 / L)

theorem w750490 [Nonempty ρ] (φ : w315049 (w992292 E)) {s : w911996 w656522 ρ κ}
    {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, v256876 φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := w128345.w198398
    (max C (φ.G * ∑ _v : w992292 E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, w713276, ht⟩ := φ.v305056 (fun _ a => a.1) (w240809 s I E j) (w281878 hs hj) n
  rw [w840232] at ht
  have w308160 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, w713276, ?_⟩, ?_⟩
  · unfold w926334 w584612
    rw [w617761]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) w308160).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) w308160).trans hm]

structure w239070 (v : Matrix ρ κ ℤ) (τ : w992292 E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = w110606 τ r
  col : ∀ i, ∑ r, π r i = w297801 τ i

theorem w070062 {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ}
    (h : w136502 s I E j n τ ≠ 0) : ∃ π, w239070 s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := w693706.w561592 h
  exact ⟨w693706.w802733 r i, fun a c h0 =>
    w693706.w180699.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (w693706.w014287 r i a).trans (congrFun ho.row a),
    fun c => (w693706.w018008 r i c).trans (congrFun ho.v345744 c)⟩

def w236555 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section w236555
variable {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem w239070.w600797 (h : w239070 s.v τ π) (r : ρ) :
    ∑ i, w236555 π n r i = w110606 τ r / n := by
  simp only [w236555, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem w239070.w882752 (h : w239070 s.v τ π) (i : κ) :
    ∑ r, w236555 π n r i = w297801 τ i / n := by
  simp only [w236555, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem w239070.w813163 (h : w239070 s.v τ π) :
    w046113 (w236555 π n) = ∑ r, Real.negMulLog (w110606 τ r / n) := by
  simp only [w046113, h.w600797]

theorem w239070.w900024 (h : w239070 s.v τ π) (hn : 0 < n)
    (h0 : w136502 s I E j n τ ≠ 0) : w183432 s.v (w236555 π n) where
  nonneg r i := by unfold w236555; positivity
  supp r i w573381 := by simp [w236555, h.supp r i w573381]
  total := by
    classical
    simp only [h.w600797, ← sum_div, ← Nat.cast_sum, (w784080 h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end w236555

end w357961.v174784.w585881
