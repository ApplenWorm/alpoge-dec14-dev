module
public import P.M38055
public import P.M59428
public import P.M24752
public import P.M94669
public import P.M95397
public import P.M87557
public import P.M30227
public import P.M66613
public import P.M41307

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580

abbrev w139866 (L η : ℝ) : ℝ → ℝ := fun x => (w913031 L (w002557 η) x : ℝ)

def w893857 (g : w566519) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def w103172 (g : w566519) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  w725566 (w139866 (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.w274817 L / 2) j₁ j₂

def w794037 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  w103172 g L m ℓ 0 (w893857 g L m (m * wd))

def w378384 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  w103172 g L m ℓ (w893857 g L m (m * wd)) (w893857 g L m ((m : ℝ) ^ 2 * wd))

def w878463 (g : w566519) (L m h : ℕ) (ℓ wd : ℝ) (iA w563421 : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ w563421 α ∧ w563421 α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (w563421 α * g.η) ∧
    g.β * Real.exp (w563421 α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ) - g.w771401 (iA α) (w563421 α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), w378384 g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.w274817 L),
      (v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.w274817 L / 3 → w794037 g L m ℓ wd μ = 0

open w357961 w357961.w080701 w903466
open w883580.w086738

theorem w259058 (hP : w932320) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : w178017) (ω : v052466) (g : w566519) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : w816080) (iA w563421 : ℕ → ℕ)
      {σ : Type} [Fintype σ] [DecidableEq σ] (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      w264242 κ ω g L m h k Y ℓ S G wd → w878463 g L m h ℓ wd iA w563421 →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ v918804 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, w755899 κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (w105730 x).2 = (w105730 x').2 → q x = q x') →
      ∀ J : ∀ x, w.w514595 sc (q x) (g.w771401 (iA (w105730 x).1) (w563421 (w105730 x).1)),
        w.w839363 J (S ^ 3)
          (∑ x, g.β * Real.exp (w563421 (w105730 x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨w568087, w546330, w363308⟩ := w356502 hP
  refine ⟨max w568087 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA w563421 σ _ _ w105730 q _ hR hE hω hn hlo hY hT hτ he w886819 hq w146431 J
  subst hω
  have hκ : 31 ≤ max w568087 31 := le_max_right _ _
  have w674770 : w568087 ≤ max w568087 31 := le_max_left _ _
  have hR₀ := hR.mono w546330 w674770
  obtain ⟨hS1, hw1, hm1, w848464, w001722, w083123, w471135, hN, w347809, w619423⟩ := w201753 hR hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := w790676 hR
  have w671926 : 0 < 2 ^ h := by positivity
  have w539986 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, w671926⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (w105730.symm (α, a)) = q (w105730.symm (a₀, a)) := fun a α =>
    w146431 _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, w378384 g L m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.w274817 L / 2 * Real.exp (((w893857 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
      w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have w378092 : ∀ a : Fin (2 ^ h), w.v753664 sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        w710744 fun μ => (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ)).toNNReal)
      (fun α => q (w105730.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : w755899 w568087 sc.ω m ℓ S wd 1 (q (w105730.symm (a₀, a))) :=
      w323483 hS1 hw1 hm1 w674770 (w886819 _)
    have := w363308 w sc.ω g L m h k Y (q (w105730.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact w851299 (funext fun α => (hqa a α).symm) this
  have w018247 : ∀ μ, 0 ≤ w378384 g L m ℓ wd μ := w680542 g L m w848464 wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg w018247
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := w378384 g L m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => w291181 g L m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have w416294 : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.w751549.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨w354103, w531552⟩ := w775994 hR hκ w674770 w416294 hU
  have w819175 : 0 ≤ (200 * ℓ) ^ w568087 := by positivity
  have w510150 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ w568087 := by
    intro a
    obtain ⟨hl, w308160, -, -⟩ := w619423 _ (w886819 (w105730.symm (a₀, a)))
    have h1 : Real.log (q (w105730.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (w308160.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ w568087) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ w568087 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) w819175) (by positivity)
    rw [← w539986]
    nlinarith [h1, h2]
  have w163874 : ∀ (α : ℕ), w849085 1 (w710744 fun μ => (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ)).toNNReal) :=
    fun α => w032818 g L m h ℓ wd α
  have w889009 : ∀ (α i : ℕ) (μ : ℝ),
      ((w710744 (fun μ => (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => w467830 g L m h ℓ wd α i μ
  have w604799 : w323743 sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (w105730.symm (x.1, x.2)) := fun x =>
    ⟨(w619423 _ (w886819 _)).2.2.1, (w619423 _ (w886819 _)).2.2.2⟩
  have w674354 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087) ≤ G :=
    fun a => (w510150 a).trans (le_trans (le_mul_of_one_le_left w354103 (by exact_mod_cast Nat.one_le_two_pow)) w531552)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087) ≤ G := by
    refine le_trans ?_ w531552
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ w568087) := Finset.sum_le_sum fun a _ => w510150 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w728137 := w178017.v753664.v227210 (w := w) hR.w219248 (n := 1) (A := 2 ^ h) w001722
    (s := fun _ _ α => w710744 fun μ => (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ)).toNNReal)
    (q := fun a α => q (w105730.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) w674354 hBs (fun _ => w471135) (fun _ _ _ α => w163874 α)
    (fun _ _ α i μ => w889009 α i μ) w604799 w378092
  have w965276 : w263960 sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      w710744 fun μ => (v117186 (2 ^ h) p.1 (w378384 g L m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => w163874 _, fun p i μ => (w889009 _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact w001722
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max w568087 31) := le_self_pow₀ w848464 (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max w568087 31) := le_self_pow₀ hm1 (by omega)
      have w430772 : ℓ ≤ S := by linarith [hR.w182705, hR.w414919, hR.w378657]
      simp only [Nat.cast_one, one_mul]
      exact (hR.w278835 P hP).trans w430772
  have hσ := w265815 w105730 w965276 (q := q) w728137
  intro X hX
  have : Nonempty σ := ⟨w105730.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr w105730, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w458178 := g.w890138
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.w521941 (P : ℕ) sc.n
      (w710744 fun μ => (v117186 (2 ^ h) (w105730 x).1 (w378384 g L m ℓ wd μ)).toNNReal)
      (g.w771401 (iA (w105730 x).1) (w563421 (w105730 x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.w521941 (P : ℕ) 1
          (w710744 fun μ => (v117186 (2 ^ h) p.1 (w378384 g L m ℓ wd μ)).toNNReal)
          (g.w771401 (iA p.1) (w563421 p.1)) := Fintype.sum_equiv w105730 _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.w521941 (P : ℕ) 1
          (w710744 fun μ => (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ)).toNNReal)
          (g.w771401 (iA α) (w563421 α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ) - g.w771401 (iA α) (w563421 α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact w061947 (P : ℕ) g L m h wd (by exact_mod_cast hm1) w848464 α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ) - g.w771401 (iA α) (w563421 α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (v117186 (2 ^ h) α (w378384 g L m ℓ wd μ) - g.w771401 (iA α) (w563421 α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.w278835 P hP
  have w819297 : S ^ 3 ≤ sc.G := hT.trans sc.w935568
  have key := w.w515271 (sc := sc) (S := S)
    (s := fun _ x => w710744 fun μ => (v117186 (2 ^ h) (w105730 x).1 (w378384 g L m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact w163874 _) (fun P x i μ => w889009 _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 w819297 ?_ ?_ ?_ X hX
  rotate_left
  · have hj0 : 0 < g.w274817 L := mul_pos g.w751549 (Real.exp_pos _)
    have w846707 : 0 ≤ t := by rw [ht]; positivity
    refine w347809 _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have w308160 := (w619423 _ (w886819 (w105730.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using w083123
  · rw [hcard]; exact hN.trans hT
  have w262360 : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (w105730.symm (a₀, a))) := fun a =>
    (w619423 _ (w886819 (w105730.symm (a₀, a)))).2.1
  have w795422 : ∑ x, g.β * Real.exp (w563421 (w105730 x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (w105730.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) := by
    rw [← Equiv.sum_comp w105730.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (w563421 α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (w563421 (w105730 x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max w568087 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (w105730.symm (a₀, a))) * I + t * (200 * ℓ) ^ w568087) =
        Real.log (q (w105730.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ w568087) :=
      fun a => by rw [w539986]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (w105730.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (w105730.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (w105730.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (w563421 α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (w619423 _ (w886819 (w105730.symm (a₀, a)))).1
            have w536068 : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (w262360 a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl w536068]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := w704142 hR hκ w674770 (ht ▸ htop)
    rw [w795422, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine w178017.v090508.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact w060726 hR hκ he

end w883580
