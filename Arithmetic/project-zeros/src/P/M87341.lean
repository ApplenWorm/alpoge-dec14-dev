module
public import P.M26065
public import P.M86618
public import P.M52190
import P.M80052
import P.M01645
import P.M90789
import P.M50049
import P.M79874
import P.M62594
import P.M08575
import P.M51185
import P.M23016
import P.M88747
import P.M31879
import P.M70893
import P.M13429
import P.M17602


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

section w019501
open w357961.w560388

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem w585126 (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) : w883580.w849085 n (v795985.v777704 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v795985.v777704
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold v795985.v777704
    split_ifs <;> simp
  · unfold v795985.v777704
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := w044520 μ
    simp only [v795985.v777704, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem w327790 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem w050219 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • v795985.w683893 c f) i = (t * (c i : ℝ≥0)) • v795985.v777704 f := by
  funext j μ
  simp [v795985.w683893, nsmul_eq_mul, mul_assoc]

private theorem w250783 (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    w192414 n (t • v795985.w683893 c f) := fun i => by
  rw [w050219]
  exact w327790 (w585126 hfm w044520) _

private theorem w670726 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • v795985.w683893 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [w050219]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold v795985.v777704
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def w115526 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := w786356 s x
  invFun x := w786356 (-s) x
  left_inv x := by simp only [w786356, Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]
  right_inv x := by simp only [w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

private theorem w518775 {q : ℕ} {a : w228079 q} (ha : w192414 n a) {Z : w131897 → Fin (q + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (u : v617641) : v050344 Z (w497057 S n a Z u) := by
  cases u with
  | none => exact w883580.Cone.w320221 S (fun i => ha _) w512847
  | some w =>
    exact (w883580.Cone.w320221 S ha (w137077.w954222 w512847 _)).mono fun ω ω' h => by simp only [h]

private theorem w079407 {q : ℕ} {a : w228079 q} (ha : w192414 n a) {ϱ : ℝ≥0} (w041845 : ∀ i, ∀ μ ∈ v383305 p, a i 0 μ ≤ ϱ)
    {E E' : w131897 → Fin (q + 1) → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (u : v617641) :
    w497057 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • w851296 W E' = w497057 S n a E u ⊞₂ ϱ • w851296 W E' := by
  cases u with
  | none => exact w883580.Cone.w717079 S (fun i => ha _) (fun i μ hμ => w041845 _ μ hμ) E E' hE
  | some w =>
    have hU : w369767 (v908891 (fun ω => w786356 (w : ZMod (p ^ n)) (E ω)) fun ω => w786356 (w : ZMod (p ^ n)) (E' ω)) :=
      w368836.w536229 hE (w546029 (w115526 (q := q) (w : ZMod (p ^ n))))
        (w546029 (w115526 (q := q) (w : ZMod (p ^ n))))
    have hL := w883580.Cone.w717079 S ha w041845 _ _ hU
    have hF : w851296 W (fun ω => w786356 (w : ZMod (p ^ n)) (E' ω)) = w851296 W E' :=
      w715882 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (w115526 (q := q) (w : ZMod (p ^ n))).injective h
    have w081924 : (fun ω => w786356 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => w786356 (w : ZMod (p ^ n)) (E ω) + w786356 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show w883580.Cone.v896483 S n a (fun ω => w786356 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • w851296 W E' =
      w883580.Cone.v896483 S n a (fun ω => w786356 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • w851296 W E'
    rw [w081924, ← hF]
    exact hL

private theorem w488480 {Γ Δ : Type} [Fintype Δ] {T : w131897 → Δ} (hT : w369767 T) {X : w131897 → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, v050344 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => y v ⊞₂ a v • w851296 W T) s = v812354 p N y s ⊞₂ (∑ v ∈ N, a v) • w851296 W T := by
  obtain ⟨B, hB, hoff⟩ := w369767.w503276 hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (v343061 (K := w702044 p) p), w560912.w746031 (B.top W) (B.v480196 W) (y (Function.invFun (v343061 (K := w702044 p) p) v)) := by
    intro v w573381
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    rw [Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective w]
    exact w036615.w043260 ((hy w hw).v187697 hoff)
  have h := w406516 p (N.map (v343061 (K := w702044 p) p)) (fun v => y (Function.invFun (v343061 (K := w702044 p) p) v)) (v343061 (K := w702044 p) p s) (w036615.w224517 B) hk
    (fun v => a (Function.invFun (v343061 (K := w702044 p) p) v))
  have hsum : ∑ v ∈ N.map (v343061 (K := w702044 p) p), a (Function.invFun (v343061 (K := w702044 p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective w]
  rw [hsum] at h
  exact h

private theorem w372236 : v617641.v500975 p (some (-1)) ≠ v617641.v500975 p (some (-2)) ∧
    v617641.v500975 p (some (-1)) ≠ v617641.v500975 p none ∧ v617641.v500975 p (some (-2)) ≠ v617641.v500975 p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem w838452 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ v795985.w592841 p, φ v = φ (v617641.v500975 p (some (-1))) + φ (v617641.v500975 p (some (-2))) + φ (v617641.v500975 p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := w372236 (p := p)
  unfold v795985.w592841
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem w809046 {q : ℕ} {t₁ t₂ t₃ : w228079 q} (h₁ : w192414 n t₁) (h₂ : w192414 n t₂) (h₃ : w192414 n t₃)
    {Z : w131897 → Fin (q + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (v : OnePoint (ZMod p)) :
    v050344 Z (v795985.w741632 S n t₁ t₂ t₃ Z v) := by
  unfold v795985.w741632
  split_ifs
  · exact w518775 S h₃ w512847 _
  · exact w518775 S h₂ w512847 _
  · exact w518775 S h₁ w512847 _

private theorem w444113 (hϖ : 0 < ϖ) (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) (r : ℕ) :
    w838105 0 (v795985.v475459 S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • w851296 W Z := by
  classical
  intro E E' hE
  have hT₁ := w250783 hfm w044520 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := w250783 hfm w044520 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ v383305 p, (ϖ • v795985.w683893 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => w670726 _ _ (fun i => by omega) ϖ i μ
  have w877967 : ∀ i, ∀ μ ∈ v383305 p, (ϖ • v795985.w683893 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => w670726 _ _ (fun i => by omega) ϖ i μ
  have hS : w369767 (v908891 (fun ω => E ω + E' ω) E') := w368836.w082672 hE
  have hT : w369767 E' := w063112.w949131 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (w115140.w882778 hS).symm
  have hi₀ : Indep E' E := (w115140.w882778 hE).symm
  have hu₁ : w369767 fun ω => E ω + E' ω := w063112.w812984 hS
  have w407711 : w369767 E := w063112.w812984 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := w372236 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = v617641.v500975 p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := v795985.w741632 S n (ϖ • v795985.w683893 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • v795985.w683893 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • v795985.w683893 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have w833458 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • w851296 W E' = L E v ⊞₂ c v • w851296 W E' := by
    intro v
    dsimp only [L, c]
    unfold v795985.w741632
    split_ifs
    · exact w079407 S hT₃ w877967 hE _
    · exact w079407 S hT₁ hb₁ hE _
    · exact w079407 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ v795985.w592841 p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [w838452]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := w488480 hT hi₁ (v795985.w592841 p) (L fun ω => E ω + E' ω)
    (fun v _ => w809046 S hT₁ hT₁ hT₃ hu₁ v) c (v617641.v500975 p (some 0))
  have k₀ := w488480 hT hi₀ (v795985.w592841 p) (L E) (fun v _ => w809046 S hT₁ hT₁ hT₃ w407711 v) c
    (v617641.v500975 p (some 0))
  rw [hsum] at k₁ k₀
  have key : v812354 p (v795985.w592841 p) (L fun ω => E ω + E' ω) (v617641.v500975 p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • w851296 W E' =
      v812354 p (v795985.w592841 p) (L E) (v617641.v500975 p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • w851296 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => v812354 p (v795985.w592841 p) z (v617641.v500975 p (some 0))) (funext w833458)
  have hF : ((4 * r : ℕ) : ℝ≥0) • w851296 W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • w851296 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • v812354 p (v795985.w592841 p) (L fun ω => E ω + E' ω) (v617641.v500975 p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • w851296 W E') (ϖ⁻¹ • v812354 p (v795985.w592841 p) (L E) (v617641.v500975 p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • w851296 W E') ≤ 0
  rw [hF, ← w658576, ← w658576, key, dist_self]

end w019501



theorem w736726 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl w202795 : ℕ, sc.ω.w953472 (w648824.v670591 sc 6) fun P =>
        w838105 (w648824.v670591 sc 6) (w967363 sc.n ϖ 0 r g f P) (w221593 (w := w) r 0 r sc.n g i₁ kl w202795 P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f w044520 hft i₁ kl w202795
  have w041374 : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.w751549
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.w158275 i → μ ∈ g.w158275 j → i = j := by
    intro i j μ hi hj
    by_contra w713276
    rcases Nat.lt_or_gt_of_ne w713276 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.w751549.le
        · exact g.w890138.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.w751549.le
        · exact g.w890138.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have w858944 : ∀ μ, w710799 g f μ ≤ sc.n := by
    intro μ
    unfold w710799
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.w158275 i
    · obtain ⟨i, w838541, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i w838541 fun j _ hji => if_neg fun w257032 => hji (hdisj j i μ w257032 hμ)]
      rw [if_pos hμ]
      exact w044520 i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (w710799 g f) := by
    unfold w710799
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have w032394 : 0 ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    exact Real.rpow_nonneg (by linarith [sc.w487912]) _
  have key : ∀ P : Nat.Primes, w838105 (w648824.v670591 sc 6) (w967363 sc.n ϖ 0 r g f P) (w221593 (w := w) r 0 r sc.n g i₁ kl w202795 P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have w512847 : w369767 (v908891 (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        w368836.w536229 hE (w546029 e) (w546029 e)
      have hZ' : w369767 fun ω (i : Fin (0 + 1)) => E' ω ((), i) := w063112.w949131 w512847
      have h0 := w444113 (w.sys P h) w041374 hfm w858944 r _ _ w512847
      have hst : ∀ _ : Fin (0 + 1), w883580.w849085 sc.n (w883580.Cone.w398937 sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold w883580.Cone.w398937
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold w883580.Cone.w398937
          split_ifs <;> simp
        · unfold w883580.Cone.w398937
          split_ifs <;> simp <;> omega
        · unfold w883580.Cone.w398937
          rw [if_neg (by omega)]
      have hb : ∀ F : w131897 → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 F →
          w883580.Cone.v896483 (w.sys P h) sc.n (w601501 r 0 r sc.n g i₁ kl w202795) F =
            ((4 * r : ℕ) : ℝ≥0) • w851296 (w.core P).W' F := by
        intro F hF
        have w051119 : w601501 r 0 r sc.n g i₁ kl w202795 =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => w883580.Cone.w398937 sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have w666177 : 5 * r - r = 4 * r := by omega
          simp only [w601501, w883580.Cone.w398937, Pi.smul_apply, smul_eq_mul, w666177]
          split_ifs <;> simp
        have hF0 : w369767 fun ω => F ω 0 := ((w834876 (E := fun α ω => F ω α)).1 hF).1 0
        rw [w051119, w883580.Cone.w273869 _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [w883580.Cone.v896483]
        rw [hu, w068635]
        rw [w883580.Cone.w206136 _ w.w012600 le_rfl hF0]
        refine w715882 (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, v040221, ZMod.natCast_zmod_val] using hω
      simp only [w967363, w221593, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans w032394
    · intro E E' _
      simp only [w967363, w221593, h, ↓reduceDIte]
      rw [dist_self]
      exact w032394
  unfold v052466.w953472
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact w032394

end w920300.v359527.w664613
