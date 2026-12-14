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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K}
namespace w765227

section w739280
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem w630224 (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul]; push_cast; ring
theorem w568373 (z : OnePoint (ZMod p) → M.F) (s) : w252820 p z (v343061 (K := K) p s) = z s := by
  simp only [w252820]; rw [Function.leftInverse_invFun (v343061 (K := K) p).injective s]
theorem w809576 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ w977391 p K, F v = ∑ s, F (v343061 p s) :=
  Finset.sum_map _ _ _
theorem w437253 {P : OnePoint K → Prop} (h : ∀ s, P (v343061 p s)) : ∀ v ∈ w977391 p K, P v :=
  fun _ w573381 => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381; exact h s
theorem w291200 : v343061 p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem w221422 : v343061 p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem w949402 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    v343061 (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • v343061 (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem w633753 : (w977391 p K).card = p + 1 := by
  simp only [w977391, Finset.card_map, Finset.card_univ, w612760]
end w739280

variable (z z' : OnePoint (ZMod p) → M.F)
theorem w904430 : w351248 z = v090231 p (w977391 p K) (w252820 p z) := rfl
theorem w766392 (t : OnePoint K) : (w351248 z).v892529 t = w590955 z t := w865830 p _ _ t
theorem w025578 : w628217.w421156 (w977391 p K) (w252820 p z) (w351248 z) := w518792 p _ _
theorem w090020 : w225675 (w351248 z) = w980156 z := w722065 p _ _ OnePoint.infty
theorem w896210 (ξ : w250134 p M) :
    w628217.w943908 (w977391 p K) (w252820 p z) ξ = ∑ s, w628217.v748064 (v343061 p s) (z s) ξ - ξ.v201174 := by
  unfold w628217.w943908; rw [w809576]; simp only [w568373]
theorem w240868 : dist (w351248 z) (w351248 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [w809576, w568373] using (w025578 z).v591684 (w025578 z')
theorem w730866 : w980156 z ≤ ∑ s, w225675 (z s) := by
  have h := w575052 p (w977391 p K) (w252820 p z) OnePoint.infty
  simp only [w809576, w568373] at h; exact h
theorem w441739 : w980156 z ≤ w980156 z' + ∑ s, dist (z s) (z' s) := by
  rw [← w090020 z, ← w090020 z']; unfold w225675
  linarith [dist_triangle (w351248 z) (w351248 z') 0, w240868 z z']
theorem w944905 (t : OnePoint K) : (w590955 z t).v463997 = ∑ s, (z s).v463997 := by
  have h := w931324 p (w977391 p K) (w252820 p z) t
  simp only [w809576, w568373] at h; exact h
theorem w004974 (y : M.F) : ∑ s, w530770 (z s) y ≤ w530770 (w351248 z) (w628217.w220534 _ y) := by
  have h := (w025578 z).le (w628217.w220534 _ y) (by simp [w628217.w106031, w628217.w060490])
  rw [w628217.w915378, w809576] at h; simp only [w568373] at h
  exact h.trans_eq (w044525 _ _)
theorem w709943 (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    w351248 (fun s => w322504.w842033 φ hφ (z s)) = (w351248 z).hom φ hφ :=
  w227901 p _ _ φ hφ
theorem w446837 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    w351248 (fun s => z (γ • s)) = (w351248 z).w091073 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine w628217.w028829 _ _ fun t => ?_
  rw [w628217.w154097, w766392, w766392]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • v343061 (K := K) p u = v343061 p (γ⁻¹ • u) := fun u => by rw [w949402, map_inv]
  have w102701 : (w977391 p K).image (γ' • ·) = w977391 p K := by
    ext v
    simp only [w977391, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, w573381⟩ => ⟨γ • u, by rw [w949402, hu, w573381]⟩,
      fun ⟨u, hu⟩ => ⟨v343061 p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← w949402, smul_inv_smul, hu]⟩⟩
  have h := w678198 p (w977391 p K) (w252820 p fun s => z (γ • s)) t γ'
  rw [w102701] at h
  refine h.symm.trans (w771558 p _ _ _ _ fun v w573381 => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 w573381
  rw [hinv, w568373, smul_inv_smul]; exact (w568373 z u).symm
theorem w550021 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (t : ℝ≥0) :
    w351248 (fun s => z s ⊞₂ t • n) = w351248 z ⊞₂ w628217.w220534 _ (((p + 1) * t) • n) := by
  have h := w230053 p (w977391 p K) (w252820 p z) hn
    (w437253 fun s => by rw [w568373]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, w633753, nsmul_eq_mul] at h; push_cast at h; exact h
theorem w211827 {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    w590955 (fun s => z s ⊞₂ t • n) v = w590955 z v ⊞₂ ((p + 1) * t) • n := by
  have h := w406516 p (w977391 p K) (w252820 p z) v hn
    (w437253 fun s => by rw [w568373]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, w633753, nsmul_eq_mul] at h; push_cast at h; exact h
theorem w639365 (γ : GL (Fin 2) (ZMod p)) : w980156 (fun s => z (γ • s)) = w980156 z :=
  w080701.w639365 γ z
theorem w343754 (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    w980156 (fun s => w322504.w842033 φ hφ (z s)) = w980156 z :=
  w001709 φ hφ z

omit [Infinite K] in
theorem w687287 (c : v174840 M) {y : M.F} (h : w560912.w746031 c.z c.z' y) : c.w954380.w392085 y = y :=
  w560912.w014939 dense_univ fun a _ => by rw [w322504.w976979.w120855]; exact c.w926285 (h a)
omit [Infinite K] in
theorem w134201 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) :
    ∃ c' : v174840 N, c'.z = w322504.w842033 φ hφ c.z ∧ c'.z' = w322504.w842033 φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨w322504.w842033 φ hφ c.z, w322504.w842033 φ hφ c.z', c.R, w322504.w253856 φ hφ c.w224517,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [w322504.w829031]
  · rw [h₁ a]
  · rw [h₂, v747052.Hom.w922136]
  · rw [h₃, v747052.Hom.w696044]
theorem w699685 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') (y : M.F) :
    w322504.w842033 φ hφ (c.w954380.w392085 y) = c'.w954380.w392085 (w322504.w842033 φ hφ y) := by
  have e : (w628217.w220534 (w143928.v122109 K) y).hom φ hφ = w628217.w220534 _ (w322504.w842033 φ hφ y) :=
    w560912.ext (funext fun _ => rfl)
  have h := w628217.w443395 (w628217.w220534 (w143928.v122109 K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, w628217.w946087, w628217.w946087, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : v174840 M)
theorem w113395 (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (w351248 fun s => z (γ • s)).w467236 j (v343061 p u) c = (w351248 z).w467236 j (v343061 p (γ • u)) c := by
  classical
  rw [w446837, w628217.w624657, w949402]
theorem w814280 (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (c' : v174840 N) (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    w322504.w842033 φ hφ ((w351248 z).w467236 j s c) =
      (w351248 fun s => w322504.w842033 φ hφ (z s)).w467236 j s c' := by
  rw [w709943 z φ hφ, w628217.w443395 _ _ _ _ φ hφ c' hz hz']
theorem w056096 : ((w351248 z).w467236 j s c).v008408 = (w590955 z OnePoint.infty).v008408 := by
  rw [w628217.w393389, ← w766392, w628217.w821571]
theorem w597825 : w225675 ((w351248 z).w467236 j s c) = w980156 z := by
  rw [w628217.w628347, w090020]
variable {c}
omit [Algebra (ZMod p) K] in
theorem w207543 (ξ : w250134 p M) {y : M.F} (hy : w560912.w746031 c.z c.z' y) :
    w530770 ξ (w628217.w220534 _ y) ≤ w530770 (ξ.w467236 j s c) y := by
  simpa only [w628217.w946087, w687287 c hy] using w628217.w049548 ξ (w628217.w220534 _ y) j s c
theorem w613053 {y : M.F} (hy : w560912.w746031 c.z c.z' y) :
    ∑ s, w530770 (z s) y ≤ w530770 ((w351248 z).w467236 j s c) y :=
  (w004974 z y).trans (w207543 j s (w351248 z) hy)
variable {z} {n n' : M.F}
theorem w378246 (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s))
    (h₁ : w560912.w746031 c.z c.z' n) (h₂ : w560912.w746031 c.z c.z' n') :
    w530770 ((w351248 z).w467236 j s c) n = ∑ s, w530770 (z s) n ∧
      w530770 (w351248 z) (w628217.w220534 _ n) = ∑ s, w530770 (z s) n ∧ w478944 n n' ((w351248 z).w467236 j s c) := by
  have : ∑ s, w530770 (z s) n + ∑ s, w530770 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.w584887 (z u)).1 (hk u)
  have := w613053 z j s h₁
  have := w613053 z j s h₂
  have := hn.w572674 ((w351248 z).w467236 j s c)
  have := w207543 j s (w351248 z) h₁
  have := w004974 z n
  refine ⟨by linarith, by linarith, ?_⟩
  change w530770 _ n + w530770 _ n' = 0; linarith
theorem w922839 (hn : w560912.w880964 n n') (hk : ∀ s, w560912.w746031 n n' (z s))
    (h₁ : w560912.w746031 c.z c.z' n) (h₂ : w560912.w746031 c.z c.z' n') (t : ℝ≥0) :
    (w351248 fun s => z s ⊞₂ t • n).w467236 j s c ⊞₂ ((p + 1) * t) • n' =
      (w351248 z).w467236 j s c := by
  obtain ⟨e₁, e₂, w484628⟩ := w378246 j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (w628217.w220534 (w143928.v254319 K p) (m • n)).w467236 j s c = m • n := by
    rw [w628217.w946087, w687287 c (c.w224517.w426290 h₁ m)]
  have hip : w530770 ((w351248 z).w467236 j s c) ((w628217.w220534 (w143928.v254319 K p) (m • n)).w467236 j s c) =
      w530770 (w351248 z) (w628217.w220534 _ (m • n)) := by
    rw [hc, w628217.w591086, w659468, w659468, e₁, e₂]
  have h := w560912.w749858 (w775528.w639134 j s c) (w775528.w907956 j s c) (w775528.w246610 j s c) _ _ hip
  change w628217.w467236 _ j s c = w628217.w467236 _ j s c ⊞₂ w628217.w467236 _ j s c at h
  rw [w550021 z hn hk t, h, hc]
  exact (hn.smul m).w527326 (hn.w305559 ((hn.w083920).2 w484628) m)

end w765227
end w357961.w080701
