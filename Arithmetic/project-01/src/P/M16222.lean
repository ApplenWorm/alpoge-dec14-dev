module

public import P.M60385
public import P.M30052

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K}
namespace w765227

section w739280
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem w630224 (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul]; push_cast; rfl
theorem w568373 (z : OnePoint (ZMod p) → M.F) (s) : w252820 p z (v343061 (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (v343061 p).injective s)
theorem w809576 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ w977391 p K, F v = ∑ s, F (v343061 p s) := Finset.sum_map _ _ _
theorem w437253 {P : OnePoint K → Prop} (h : ∀ s, P (v343061 p s)) : ∀ v ∈ w977391 p K, P v := fun v w573381 => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
  exact h s
theorem w291200 : v343061 p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [v343061]
theorem w221422 : v343061 p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem w949402 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    v343061 (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • v343061 (K := K) p s := OnePoint.map_smul _ γ s
end w739280

variable (z z' : OnePoint (ZMod p) → M.F)
theorem w904430 : w351248 z = v090231 p (w977391 p K) (w252820 p z) := rfl
theorem w766392 (t : OnePoint K) : (w351248 z).v892529 t = w590955 z t := w865830 ..
theorem w025578 : w628217.w421156 (w977391 p K) (w252820 p z) (w351248 z) := w518792 ..
theorem w090020 : w225675 (w351248 z) = w980156 z := w722065 ..
theorem w896210 (ξ : w250134 p M) :
    w628217.w943908 (w977391 p K) (w252820 p z) ξ = ∑ s, w628217.v748064 (v343061 p s) (z s) ξ - ξ.v201174 := by
  simp only [w628217.w943908, w809576, w568373]
theorem w240868 : dist (w351248 z) (w351248 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [w809576, w568373] using (w025578 z).v591684 (w025578 z')
theorem w730866 : w980156 z ≤ ∑ s, w225675 (z s) := by
  simpa only [w809576, w568373] using! w575052 p (w977391 p K) (w252820 p z) OnePoint.infty
theorem w441739 : w980156 z ≤ w980156 z' + ∑ s, dist (z s) (z' s) := by
  rw [← w090020, ← w090020]
  unfold w225675
  linarith [w240868 z z', dist_triangle (w351248 z) (w351248 z') 0]
theorem w944905 (t : OnePoint K) : (w590955 z t).v463997 = ∑ s, (z s).v463997 := by
  simpa only [w809576, w568373] using! w931324 p (w977391 p K) (w252820 p z) t
theorem w004974 (y : M.F) : ∑ s, w530770 (z s) y ≤ w530770 (w351248 z) (w628217.w220534 _ y) := by
  have fin : (w628217.w220534 (w143928.v254319 K p) y).w106031 := by rw [w628217.w106031, w628217.w060490]; exact ENNReal.zero_ne_top
  simpa only [w628217.w915378, w809576, w568373, w044525 (w628217.w220534 _ y)] using (w025578 z).le _ fin
theorem w709943 (φ : M.tov747052.Hom N.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    w351248 (fun s => w322504.w842033 φ hφ (z s)) = (w351248 z).hom φ hφ := w227901 p (w977391 p K) (w252820 p z) φ hφ
theorem w446837 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    w351248 (fun s => z (γ • s)) = (w351248 z).w091073 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (w977391 p K).image (γ' • ·) = w977391 p K := by
    refine Finset.eq_of_subset_of_card_le (fun v w573381 => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 w573381
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, w949402 γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine w628217.w028829 _ _ fun t => ?_
  rw [w628217.w154097, w904430, w904430, w865830, w865830, ← w678198 p _ _ t γ', image]
  refine w771558 p _ _ _ _ (w437253 fun s => ?_)
  have : γ'⁻¹ • v343061 (K := K) p s = v343061 p (γ⁻¹ • s) := by rw [w949402, map_inv]
  rw [this, w568373, w568373, smul_inv_smul]
theorem w550021 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (t : ℝ≥0) :
    w351248 (fun s => z s ⊞₂ t • n) = w351248 z ⊞₂ w628217.w220534 _ (((p + 1) * t) • n) := by
  have := w230053 p (w977391 p K) (w252820 p z) hn (w437253 fun s => by rw [w568373]; exact hk s) fun _ => t
  rw [w809576, Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem w211827 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    w590955 (fun s => z s ⊞₂ t • n) v = w590955 z v ⊞₂ ((p + 1) * t) • n := by
  have := w406516 p (w977391 p K) (w252820 p z) v hn (w437253 fun s => by rw [w568373]; exact hk s) fun _ => t
  rw [w809576, Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem w639365 (γ : GL (Fin 2) (ZMod p)) : w980156 (fun s => z (γ • s)) = w980156 z := by
  classical
  have h := ((w351248 z).w870212 (w351248 z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [w206583, w206583, ← w446837, w090020, w090020] at h
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h
theorem w343754 (φ : M.tov747052.Hom N.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    w980156 (fun s => w322504.w842033 φ hφ (z s)) = w980156 z := by
  rw [w980156, ← w766392, w709943, w628217.w884748, w438667, w766392, w980156]

omit [Infinite K] in
theorem w687287 (c : v174840 M) {y : M.F} (h : w560912.w746031 c.z c.z' y) : c.w954380.w392085 y = y :=
  w560912.ext (funext fun t => c.w926285 (h t))
omit [Infinite K] in
theorem w134201 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    ∃ c' : v174840 N, c'.z = w322504.w842033 φ hφ c.z ∧ c'.z' = w322504.w842033 φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (w253856 φ hφ).2 c.w224517, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem w699685 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') (y : M.F) :
    w322504.w842033 φ hφ (c.w954380.w392085 y) = c'.w954380.w392085 (w322504.w842033 φ hφ y) := by
  have w220534 : (w628217.w220534 (w143928.v122109 K) y).hom φ hφ = w628217.w220534 _ (w322504.w842033 φ hφ y) :=
    w628217.w028829 _ _ fun s => by rw [w628217.w884748, w628217.w714518, w628217.w714518]
  rw [← w628217.w946087 (Λ := w143928.v122109 K) 0 OnePoint.infty c, ← w628217.w946087 (Λ := w143928.v122109 K) 0 OnePoint.infty c',
    ← w220534, w628217.w443395 _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : v174840 M)
theorem w113395 (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (w351248 fun s => z (γ • s)).w467236 j (v343061 p u) c = (w351248 z).w467236 j (v343061 p (γ • u)) c := by
  classical
  rw [w446837, w628217.w624657, w949402]
theorem w814280 (φ : M.tov747052.Hom N.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (c' : v174840 N) (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    w322504.w842033 φ hφ ((w351248 z).w467236 j s c) = (w351248 fun s => w322504.w842033 φ hφ (z s)).w467236 j s c' := by
  rw [w709943, w628217.w443395 _ _ _ c φ hφ c' hz hz']
theorem w056096 : ((w351248 z).w467236 j s c).v008408 = (w590955 z OnePoint.infty).v008408 := by
  rw [w628217.w393389, ← w766392, w628217.w821571]
theorem w597825 : w225675 ((w351248 z).w467236 j s c) = w980156 z := by rw [w628217.w628347, w090020]
variable {c}
omit [Algebra (ZMod p) K] in
theorem w207543 (ξ : w250134 p M) {y : M.F} (hy : w560912.w746031 c.z c.z' y) :
    w530770 ξ (w628217.w220534 _ y) ≤ w530770 (ξ.w467236 j s c) y := by
  have := ξ.w049548 (w628217.w220534 _ y) j s c
  rwa [w628217.w946087, w687287 c hy] at this
theorem w613053 {y : M.F} (hy : w560912.w746031 c.z c.z' y) : ∑ s, w530770 (z s) y ≤ w530770 ((w351248 z).w467236 j s c) y :=
  (w004974 z y).trans (w207543 j s _ hy)
variable {z} {n n' : M.F}
theorem w378246 (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (h₁ : w560912.w746031 c.z c.z' n)
    (h₂ : w560912.w746031 c.z c.z' n') : w530770 ((w351248 z).w467236 j s c) n = ∑ s, w530770 (z s) n ∧
      w530770 (w351248 z) (w628217.w220534 _ n) = ∑ s, w530770 (z s) n ∧ w478944 n n' ((w351248 z).w467236 j s c) := by
  have sum : ∑ s, w530770 (z s) n + ∑ s, w530770 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.w584887 _).1 (hk s)
  have := hn.w572674 ((w351248 z).w467236 j s c)
  have := w004974 z n
  have := w207543 j s (w351248 z) h₁
  have := w613053 z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [w478944]; linarith
theorem w922839 (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (h₁ : w560912.w746031 c.z c.z' n)
    (h₂ : w560912.w746031 c.z c.z' n') (t : ℝ≥0) :
    (w351248 fun s => z s ⊞₂ t • n).w467236 j s c ⊞₂ ((p + 1) * t) • n' = (w351248 z).w467236 j s c := by
  obtain ⟨e₁, e₂, par⟩ := w378246 j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have w403448 : w560912.w746031 c.z c.z' (r • n) := (c.w224517.w584887 _).2 (w478944.smul ((c.w224517.w584887 _).1 h₁) r)
  have w220534 : (w628217.w220534 (w143928.v254319 K p) (r • n)).w467236 j s c = r • n := by rw [w628217.w946087, w687287 c w403448]
  have box : w628217.w467236 (w351248 z ⊞₂ w628217.w220534 _ (r • n)) j s c =
      (w351248 z).w467236 j s c ⊞₂ (w628217.w220534 (w143928.v254319 K p) (r • n)).w467236 j s c := by
    refine w560912.w749858 _ _ _ _ _ ?_
    change w530770 ((w351248 z).w467236 j s c) ((w628217.w220534 (w143928.v254319 K p) (r • n)).w467236 j s c) = _
    rw [w220534, w628217.w591086, w659468, w659468, e₁, e₂]
  rw [w550021 z hn hk, box, w220534]
  exact w478944.v193183 (w586972 hn r) (par.v391426 r)

end w765227
end w357961.w080701
