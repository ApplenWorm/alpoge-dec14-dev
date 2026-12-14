module

public import P.M69444
public import P.M50558
public import P.M60266
public import P.M83858
import P.M90789
import P.M01645
import P.M11071
import P.M79874
import P.M74034
import P.M07926
import P.M44795
import P.M94378
import P.M05742
import P.M43617
import P.M14974
import P.M90292
import P.M26407
import P.M62551
import P.M88747
import P.M28661
import P.M68071
import P.M31879
import P.M50030
import P.M30734
import P.M94947
import P.M19375
import P.M10674
import P.M65838
import P.M71135
import P.M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w114285

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)

theorem w906807 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : w131897 → σ → Γ} (hF : w369767 F)
    (α : σ) : w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

theorem w161580 {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    v040221 p m (w786356 (v : ZMod (p ^ n)) x i) = w786356 (v : ZMod (p ^ m)) (fun l => v040221 p m (x l)) i := by
  simp only [w659106 hmn, w786356, w846005, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem w504078 {r m n : ℕ} (hmn : m ≤ n) {a : w228079 r} (ha : w192414 m a) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (v : v617641) :
    w497057 S n a Z v = w497057 S m a (fun ω i => v040221 p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [w497057, w541456, w883580.Cone.v896483]
    refine w660159 fun α _ => ?_
    exact (w883580.Cone.w761562 S (ha (Fin.rev α)) hmn (w906807 w512847 α)).2
  | some u =>
    simp only [w497057, w085783, w883580.Cone.v896483]
    refine w660159 fun α _ => ?_
    rw [(w883580.Cone.w761562 S (ha α) hmn (w906807 (w920300.w047857.w137077.w954222 w512847 _) α)).2]
    congr 1
    funext ω
    exact w161580 hmn u (Z ω) α

theorem w134046 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (k : ℕ) : w849085 n (k • a) := by
  have h := w920300.w440283.w491507 ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem w158575 {m : ℕ} {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) :
    w192414 m (v993865 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  w134046 (w920300.Filter.w188464.w447364 w117811 m) _

theorem w802653 {r n : ℕ} {a : w228079 r} (ha : w192414 n a) (c : ℝ≥0) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (v : v617641) : w497057 S n (c • a) Z v = c • w497057 S n a Z v := by
  cases v with
  | none => exact w883580.Cone.w273869 S (fun i => ha (Fin.rev i)) c w512847
  | some u => exact w883580.Cone.w273869 S ha c (w920300.w047857.w137077.w954222 w512847 _)

theorem w166863 {Γ : Type} {Z : w131897 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, v050344 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => w834850 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w849039.w005887 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem w681309 {κ r n : ℕ} (w499190 : ℝ≥0) {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥)
    {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (hrn : r ≤ n) :
    v050344 Z (w211686 S w499190 𝒥 Z) := by
  unfold w211686
  refine w357961.w560388.v362312.w489698 (fun x _ => w166863 _ _ fun k _ => ?_) _
  refine v050344.mono (w920300.w047857.w119199 S (fun i => ?_) (w906807 w512847 k) _) fun ω ω' h => by rw [h]
  exact w920300.w440283.w491507 (w883580.Cone.w329844.w650086 (w158575 w117811 i) hrn) _

theorem w010602 {κ r n : ℕ} (hrn : r ≤ n) (w499190 : ℝ≥0) {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥)
    {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w211686 S w499190 𝒥 Z = w211686 S w499190 𝒥 (fun ω k i => v040221 p r (Z ω k i)) := by
  unfold w211686
  congr 1
  funext x
  refine w660159 fun k _ => ?_
  exact w504078 S hrn (fun i => w920300.w440283.w491507 (w158575 w117811 i) _) (w906807 w512847 k) _

theorem w301400 (v : Fin 3) : w364621 (v253188 v) = 5 * (v599770 v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [w364621, v253188, v599770, A, Real.coe_toNNReal'] <;> norm_num

theorem w894238 {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥)
    {E : w131897 → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : w369767 E) :
    v812354 p (w747023 p) (fun x => (ϖ * w364621 (v253188 (w812163 p x))) • w381257 Finset.univ fun k : Fin κ =>
      w497057 S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • w883580.Cone.w398937 m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0)) = w211686 S (5 * ϖ) 𝒥 E := by
  unfold w211686
  congr 1
  funext x
  rw [w024786]
  refine w660159 fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • w883580.Cone.w398937 m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      v993865 m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← w802653 S (w158575 w117811) _ (w906807 hE k), w301400]
  congr 2
  ring

end Digits

section w745295

variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ]

theorem w745217 (Z : w131897 → Γ) (c : ℝ≥0) (z : W.M.F) : w831599 Z (c • z) = c • w831599 Z z := by
  have hp := w304560 (w140289 Z).1 (w140289 Z).2 z
  have hp1 : v050344 Z (w831599 Z z) := hp.1
  have hp2 : w530770 z (w831599 Z z) = w225675 (w831599 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, v050344 Z u → w530770 z u ≤ w530770 (w831599 Z z) u := fun u hu => hp.2.2.1 u hu
  refine w894829.w340780 (w140289 Z).1 (w140289 Z).2 ((w140289 Z).1.smul c _ hp1)
    (fun v w573381 => ?_) ?_
  · rw [w903466.w126598, w903466.w126598]
    exact mul_le_mul_of_nonneg_left (hp3 v w573381) (NNReal.coe_nonneg c)
  · rw [w903466.w889675, w903466.w335579, hp2]
    exact le_of_eq (by ring)

theorem w861007 [W.IsDense] {X : w131897 → Γ} (hX : w369767 X) {u : W.M.F} (hu : v050344 X u) (θ c : ℝ≥0) :
    v036057 W (c * θ) (c • u) = c • v036057 W θ u := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hcu : v050344 X (c • u) := (w140289 X).1.smul c _ hu
  rw [w705388 hB hcu (c * θ), w705388 hB hu θ, mul_smul, ← w903466.w658576, w745217]

end w745295

section w098394

theorem w861081 {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → w131897 → ZMod (p ^ n)} {V : σ → w131897 → ℤ} (h : w098394 τ E V) :
    w098394 τ (fun α ω => v040221 p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (w357961.w080701.v724198.w344807 fun ω hω => ?_) (h.2 α)⟩
  · refine w357961.w075803.w284437.w460177 h.1 (fun x α => v040221 p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact w315292 hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show v040221 p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [w659106 hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show v040221 p m (E α ω) = w398963 (p ^ m) (V α) ω
    rw [he]
    simp only [w398963, w659106 hmn, map_intCast]

end w098394

end w920300.Filter.w114285
