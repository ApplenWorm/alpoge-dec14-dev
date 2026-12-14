module

public import P.M41141
public import P.M80661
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
namespace w920300.v795985.w618502
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem w040156 (hf : w533285 p n ϖ f) : w883580.w849085 n (v777704 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v777704
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold v777704
    split_ifs <;> simp
  · unfold v777704
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [v777704, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem w491507 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem w701318 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • w683893 c f) i = (t * (c i : ℝ≥0)) • v777704 f := by
  funext j μ
  simp [w683893, nsmul_eq_mul, mul_assoc]

private theorem w562913 (hf : w533285 p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    w192414 n (t • w683893 c f) := fun i => by
  rw [w701318]
  exact w491507 (w040156 hf) _

private theorem w634051 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • w683893 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [w701318]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold v777704
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem w038246 (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    w883580.Cone.v296260 p n (t • a) = t * w883580.Cone.v296260 p n a := by
  unfold w883580.Cone.v296260
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold w254600 w883580.v036057
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ v383305 p <;> simp [h]

private theorem w663112 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    w790473 p n (t • w683893 c f) = t * (∑ i, (c i : ℝ)) * w883580.Cone.v296260 p n (v777704 f) := by
  unfold w790473
  simp only [w701318, w038246, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem w849986 (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def w839386 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := w786356 s x
  invFun x := w786356 (-s) x
  left_inv x := by simp only [w786356, Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]
  right_inv x := by simp only [w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

private theorem w675615 {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w883580.w849085 n (A α)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    w530770 (w883580.Cone.v896483 S n A E) (w851296 W E) = ∑ α, w883580.Cone.v296260 p n (A α) := by
  classical
  have w413653 : ∀ α, w369767 fun ω => E ω α := fun α => ((w834876 (E := fun α ω => E ω α)).1 hE).1 α
  have w721131 : ∀ α, w704569 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have w749115 : ∀ α, w530770 (w851296 W E) (w883580.w255659 S n (A α) fun ω => E ω α) = w883580.Cone.v296260 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := w883580.Cone.w154760 hE (w413653 α) (w721131 α)
    rw [w715882 h₂ h₁]
    exact w883580.Cone.w186632 S (hA α) (w413653 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, v050344 E (w883580.w255659 S n (A α) fun ω => E ω α) :=
    fun α _ => ((w883580.Cone.w005909 S (hA α)).eqv.v062926 (w413653 α)).mono (w721131 α)
  have h := (w883580.Cone.w095176 hE (fun α => w883580.w255659 S n (A α) fun ω => E ω α) _ hfix).2
  rw [w044525]
  show w530770 _ (w381257 Finset.univ fun α => w883580.w255659 S n (A α) fun ω => E ω α) = _
  rw [w381257, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => w749115 α

private theorem w714199 {q : ℕ} {a : w228079 q} (ha : w192414 n a) {Z : w131897 → Fin (q + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (u : v617641) : v050344 Z (w497057 S n a Z u) := by
  cases u with
  | none => exact w883580.Cone.w320221 S (fun i => ha _) w512847
  | some w =>
    exact (w883580.Cone.w320221 S ha (w137077.w954222 w512847 _)).mono fun ω ω' h => by simp only [h]

private theorem w839502 {q : ℕ} {a : w228079 q} (ha : w192414 n a) {Z : w131897 → Fin (q + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (u : v617641) : w530770 (w497057 S n a Z u) (w851296 W Z) = w790473 p n a := by
  cases u with
  | none =>
    show w530770 (w883580.Cone.v896483 S n (a ∘ Fin.rev) Z) (w851296 W Z) = _
    rw [w675615 S (A := a ∘ Fin.rev) (fun i => ha _) w512847, w790473]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show w530770 (w883580.Cone.v896483 S n a fun ω => w786356 (w : ZMod (p ^ n)) (Z ω)) (w851296 W Z) = _
    have hF : w851296 W Z = w851296 W fun ω => w786356 (w : ZMod (p ^ n)) (Z ω) :=
      w715882 (fun ω ω' h => (w839386 (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, w675615 S ha (w137077.w954222 w512847 _), w790473]

private theorem w934706 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (w512847 : w369767 Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, v050344 Z (z v)) (s : OnePoint (ZMod p)) :
    w530770 (v812354 p N z s) (w851296 W Z) = ∑ v ∈ N, w530770 (z v) (w851296 W Z) := by
  obtain ⟨B, hB⟩ := w368836.w763413 w512847
  have w825371 : w560912.w880964 (w851296 W Z) (B.v480196 W) := by
    rw [← hB.top]
    exact w036615.w224517 B
  have w028350 : ∀ v ∈ N, w560912.w746031 (w851296 W Z) (B.v480196 W) (z v) := fun v w573381 => by
    rw [← hB.top]
    exact w036615.w626181 ((hz v w573381).on (le_of_eq hB.symm))
  have w484628 : ∀ v ∈ N, w478944 (w851296 W Z) (B.v480196 W) (z v) := fun v w573381 =>
    (w560912.w880964.w083920 w825371).1 (w028350 v w573381)
  have w423081 : w478944 (w851296 W Z) (B.v480196 W) (v812354 p N z s) := w159237.w941638 N s w825371 w484628
  have e₀ := (w560912.w880964.w584887 w825371 _).1 ((w560912.w880964.w083920 w825371).2 w423081)
  have e₁ : ∀ v ∈ N, w530770 (z v) (w851296 W Z) + w530770 (z v) (B.v480196 W) = 0 := fun v w573381 =>
    (w560912.w880964.w584887 w825371 _).1 (w028350 v w573381)
  have h₁ := w159237.w516692 N (z := z) s (w851296 W Z)
  have h₂ := w159237.w516692 N (z := z) s (B.v480196 W)
  have hs : ∑ v ∈ N, w530770 (z v) (B.v480196 W) = -∑ v ∈ N, w530770 (z v) (w851296 W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v w573381 => by linarith [e₁ v w573381]
  linarith

private theorem w430498 {Γ Δ : Type} [Fintype Δ] {T : w131897 → Δ} (hT : w369767 T) {X : w131897 → Γ} (hi : Indep T X)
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

private theorem w325653 {q : ℕ} {a : w228079 q} (ha : w192414 n a) {ϱ : ℝ≥0} (w041845 : ∀ i, ∀ μ ∈ v383305 p, a i 0 μ ≤ ϱ)
    {E E' : w131897 → Fin (q + 1) → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (u : v617641) :
    w497057 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • w851296 W E' = w497057 S n a E u ⊞₂ ϱ • w851296 W E' := by
  cases u with
  | none => exact w883580.Cone.w717079 S (fun i => ha _) (fun i μ hμ => w041845 _ μ hμ) E E' hE
  | some w =>
    have hU : w369767 (v908891 (fun ω => w786356 (w : ZMod (p ^ n)) (E ω)) fun ω => w786356 (w : ZMod (p ^ n)) (E' ω)) :=
      w368836.w536229 hE (w546029 (w839386 (q := q) (w : ZMod (p ^ n))))
        (w546029 (w839386 (q := q) (w : ZMod (p ^ n))))
    have hL := w883580.Cone.w717079 S ha w041845 _ _ hU
    have hF : w851296 W (fun ω => w786356 (w : ZMod (p ^ n)) (E' ω)) = w851296 W E' :=
      w715882 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (w839386 (q := q) (w : ZMod (p ^ n))).injective h
    have w081924 : (fun ω => w786356 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => w786356 (w : ZMod (p ^ n)) (E ω) + w786356 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show w883580.Cone.v896483 S n a (fun ω => w786356 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • w851296 W E' =
      w883580.Cone.v896483 S n a (fun ω => w786356 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • w851296 W E'
    rw [w081924, ← hF]
    exact hL

private theorem w439264 {q : ℕ} {a : w228079 q} (ha : w192414 n a) (g : w328301) {E : w131897 → Fin (q + 1) → ZMod (p ^ n)}
    (hE : w369767 E) (u : v617641) : g • w497057 S n a E u = w497057 S n a (w205776 g E) u := by
  cases u with
  | none => exact (w883580.Cone.w339247 S (fun i => ha _)).eqv g E hE
  | some w => exact (w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 hE _)

private theorem w776285 : v617641.v500975 p (some (-1)) ≠ v617641.v500975 p (some (-2)) ∧
    v617641.v500975 p (some (-1)) ≠ v617641.v500975 p none ∧ v617641.v500975 p (some (-2)) ≠ v617641.v500975 p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem w267378 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ w592841 p, φ v = φ (v617641.v500975 p (some (-1))) + φ (v617641.v500975 p (some (-2))) + φ (v617641.v500975 p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := w776285 (p := p)
  unfold w592841
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem w819746 {q : ℕ} (t₁ t₂ t₃ : w228079 q) (Z : w131897 → Fin (q + 1) → ZMod (p ^ n)) :
    w741632 S n t₁ t₂ t₃ Z (v617641.v500975 p (some (-1))) = w497057 S n t₁ Z (some (-1)) ∧
    w741632 S n t₁ t₂ t₃ Z (v617641.v500975 p (some (-2))) = w497057 S n t₂ Z (some (-2)) ∧
    w741632 S n t₁ t₂ t₃ Z (v617641.v500975 p none) = w497057 S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := w776285 (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold w741632
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem w023505 {q : ℕ} {t₁ t₂ t₃ : w228079 q} (h₁ : w192414 n t₁) (h₂ : w192414 n t₂) (h₃ : w192414 n t₃)
    {Z : w131897 → Fin (q + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (v : OnePoint (ZMod p)) :
    v050344 Z (w741632 S n t₁ t₂ t₃ Z v) := by
  unfold w741632
  split_ifs
  · exact w714199 S h₃ w512847 _
  · exact w714199 S h₂ w512847 _
  · exact w714199 S h₁ w512847 _

theorem w894252 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w530770 (v475459 S n ϖ r 0 f Z) (w851296 W Z) = 5 * r * (r + 1) * w883580.Cone.v296260 p n (v777704 f) := by
  have hT₁ := w562913 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := w562913 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold v475459
  rw [w126598, w934706 w512847 _ _ (fun v _ => w023505 S hT₁ hT₁ hT₃ w512847 v), w267378]
  obtain ⟨e₁, e₂, e₃⟩ := w819746 S (ϖ • w683893 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • w683893 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • w683893 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, w839502 S hT₁ w512847, w839502 S hT₁ w512847, w839502 S hT₃ w512847, w663112, w663112]
  have hs := w849986 r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * w883580.Cone.v296260 p n (v777704 f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * w883580.Cone.v296260 p n (v777704 f)) * hinv

theorem w845786 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f) :
    Eqv (v475459 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := w562913 hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := w562913 hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold v475459
  rw [smul_comm g ϖ⁻¹, w862898]
  refine congrArg (fun z => ϖ⁻¹ • v812354 p (w592841 p) z (v617641.v500975 p (some 0))) (funext fun v => ?_)
  unfold w741632
  split_ifs
  · exact w439264 S hT₃ g hE _
  · exact w439264 S hT₁ g hE _
  · exact w439264 S hT₁ g hE _

theorem w577208 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f) :
    w838105 0 (v475459 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • w851296 W Z := by
  classical
  intro E E' hE
  have hT₁ := w562913 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := w562913 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ v383305 p, (ϖ • w683893 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => w634051 _ _ (fun i => by omega) ϖ i μ
  have w877967 : ∀ i, ∀ μ ∈ v383305 p, (ϖ • w683893 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => w634051 _ _ (fun i => by omega) ϖ i μ
  have hS : w369767 (v908891 (fun ω => E ω + E' ω) E') := w368836.w082672 hE
  have hT : w369767 E' := w063112.w949131 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (w115140.w882778 hS).symm
  have hi₀ : Indep E' E := (w115140.w882778 hE).symm
  have hu₁ : w369767 fun ω => E ω + E' ω := w063112.w812984 hS
  have w407711 : w369767 E := w063112.w812984 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := w776285 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = v617641.v500975 p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := w741632 S n (ϖ • w683893 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • w683893 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • w683893 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have w833458 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • w851296 W E' = L E v ⊞₂ c v • w851296 W E' := by
    intro v
    dsimp only [L, c]
    unfold w741632
    split_ifs
    · exact w325653 S hT₃ w877967 hE _
    · exact w325653 S hT₁ hb₁ hE _
    · exact w325653 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ w592841 p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [w267378]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := w430498 hT hi₁ (w592841 p) (L fun ω => E ω + E' ω)
    (fun v _ => w023505 S hT₁ hT₁ hT₃ hu₁ v) c (v617641.v500975 p (some 0))
  have k₀ := w430498 hT hi₀ (w592841 p) (L E) (fun v _ => w023505 S hT₁ hT₁ hT₃ w407711 v) c
    (v617641.v500975 p (some 0))
  rw [hsum] at k₁ k₀
  have key : v812354 p (w592841 p) (L fun ω => E ω + E' ω) (v617641.v500975 p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • w851296 W E' =
      v812354 p (w592841 p) (L E) (v617641.v500975 p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • w851296 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => v812354 p (w592841 p) z (v617641.v500975 p (some 0))) (funext w833458)
  have hF : ((10 * r : ℕ) : ℝ≥0) • w851296 W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • w851296 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • v812354 p (w592841 p) (L fun ω => E ω + E' ω) (v617641.v500975 p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • w851296 W E') (ϖ⁻¹ • v812354 p (w592841 p) (L E) (v617641.v500975 p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • w851296 W E') ≤ 0
  rw [hF, ← w658576, ← w658576, key, dist_self]

end w920300.v795985.w618502
