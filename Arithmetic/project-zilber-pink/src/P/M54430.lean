module

public import P.M69870
public import P.M01645
public import P.M86313
import P.M04597
import P.M47207
import P.M01722
import P.M09290
import P.M47222

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492 w515790

section w206673

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} (S : w357961.w560388.w911996 D) {n : ℕ}

private theorem w100786 {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → w131897 → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    w839212 S n b E i j s =
      Cone.v896483 S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold w839212 w026286
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem w440379 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    w369767 fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := w357961.w080701.w695525.w571633 hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem w514365 {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end w206673

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem w159446 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) :
    let x := w839212 S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, w225675 (x s) ^ 2 = w341241 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * w341241 p n b - 2 * N.card * w517651 p n (b none) (b (some (.inr j))) ≤
      w225675 (v812354 p N (w072395 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (v812354 p N (w072395 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * w139207 * T := by
  intro x
  have w713276 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.v896483 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => w100786 S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), w369767 fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := w440379 hE w713276
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.w682671 S hb w713276 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne w713276.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have w532320 : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := w713276.symm
  have hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (w328243 m μ h0).2
  have w183210 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v w573381 h => w814082 (h ▸ w573381)
  have w512847 : Indep (fun ω α => E α ω) (fun _ : w131897 => ()) := w357961.w080701.v724198.w873154 hE.1
  have hy : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => w357961.w080701.v887503.w918122 _
  have hL : ∀ r, v812354 p N (w072395 x) r = v812354 p N (fun v => Cone.v896483 S n b (fun ω => Function.update
      (fun α => E α ω) none (w339665 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine w357961.w080701.w714229.w996528 N r fun v w573381 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd w573381 w814082
    | coe w =>
      rw [w357961.w903466.w360789]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.w518974 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have w459568 : ∀ w : ZMod p, v812354 p N (w072395 x) w = (N.card : ℝ≥0) • Cone.v896483 S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.w240574 S hW hb w713276 hac hk hd w183210 hE w512847 hy w).trans ?_
    rw [w357961.w080701.w714229.w971349, w357961.w903466.w360789]
    simp only [Int.cast_natCast]
    rfl
  have w306636 : (0 : ℝ) < N.card := by exact_mod_cast w532320
  have w463900 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← w357961.w903466.w206583, Cone.w241033 S hb hb (hU _)]
    rfl
  · rw [w357961.w080701.w714229.w697910 N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.w347684 S hW hb w713276 hac hk hd w183210 hE w512847 hy 0).symm
    rw [w357961.w080701.w714229.w971349]
    have h0 : w225675 (0 : W.M.F) = 0 := by simp [w225675]
    have hs := w514365 b w713276 (b none - t) (b (some (.inr j)) + t) (fun a => Cone.v376252 p n a a)
    rw [h0, hs]
    have hg := w818887 (p := p) (n := n) hW w532320 hlo (hb none) (hb _) (fun m μ => hint m μ) w328243
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * w517651 p n (b none) (b (some (.inr j)))) =
        2 * N.card * w517651 p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold w341241
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have w107972 : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ w107972, w459568, hxs, w357961.w903466.v039638, NNReal.coe_natCast]
    have hst := w394064 w532320 hlo hlh (hb none) (hb _) (fun m μ => hint m μ) w328243
    have hA : ∀ β, w849085 n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne w713276] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have w167635 : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := w120926 (a := b none) (c := b (some (.inr j))) w532320 hlo hlh w328243 m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have w846707 := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg w846707]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne w713276, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg w846707]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) w306636.le
    have hsum : ∑ β, Cone.w521941 p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.w521941 p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => w736066 (w167635 β)
        _ = _ := by simp
    have key := (Cone.w908778 S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.v896483 S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.v896483 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have w966046 : 0 ≤ X := dist_nonneg
    have w354103 : 0 ≤ w139207 := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have w578035 : hi ^ 2 ≤ w139207 ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * w139207) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * w139207 ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) w578035 (sq_nonneg _) (by positivity)
        _ = (T * w139207) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end w883580
