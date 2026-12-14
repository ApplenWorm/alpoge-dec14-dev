module

public import P.M18644
public import P.M05742
public import P.M81169
public import P.M44795
public import P.M73837
public import P.M30314
public import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w146217

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w379419 (S : w911996 D) (hW : w883580.w356041) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w883580.w849085 n (b β)) (hc : ∀ β, w883580.w849085 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ v383305 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K w682902 : 𝔅 → w228079 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (w138854 : ∀ β i j μ, w682902 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b β j μ) (s : ℤ) :
    w225675 (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, w225675 (w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, w192414 n ((3 * a) • w682902 β) := by
    intro β i
    have w639332 : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have w846707 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have w038255 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : w687699 r i ≤ (r : ℝ) / 2 := by
        unfold w920300.w047857.w687699
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have w672386 := (hc β).1 j
      have w367314 := (hb β).1 j
      have w734129 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • w682902 β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, w138854]
      show Measurable fun μ => ((3 * a) • w682902 β) i j μ
      rw [this]
      exact measurable_const.mul (w672386.add (w734129.mul w367314))
    · obtain ⟨w708367, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (w708367 + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, w138854]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact w639332 j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, w138854]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, w138854, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have w108399 : ∀ β, w369767 fun ω => Z ω β := fun β =>
    w512847.comp (w904530 (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, v050344 (fun ω => Z ω β) (t β) := fun β => w119199 S (hT β) (w108399 β) (some s)
  have w239835 : ∀ β, w521195 (t β) := fun β => w328026 S (hT β) (w108399 β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      w225675 ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => w225675 (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → v050344 (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact w357961.w080701.v887503.w918122 _
    | cons β l ih =>
      intro hnd
      obtain ⟨w061750, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, w679092⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        w369767.w589678 (E := fun β ω => Z ω β) w512847 (i := Subtype.val) fun γ => γ.2
      have hy := w679092 β w061750
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (w368836.w375557 hind (w239835 β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [w206583, w206583] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have w713276 : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine w565168.w005887 ((hfix β).mono fun ω ω' h => ?_) (w679092 a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, w713276⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end w920300.v493898.w146217
