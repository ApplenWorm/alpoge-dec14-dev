module

public import P.M41636
public import P.M03255
import P.M78003

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {D S C R : Type}

private theorem w107211 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (v480059 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => w489524.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def w836529 {𝒜 : S → Type} (u : C → ∀ σ, v879065 (𝒜 σ)) (c : C) (z : ℕ × S) : v879065 (𝒜 z.2) :=
  (u c z.2).v563462 (1 / (z.1 + 1))

def w305079 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, v879065 (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).w570589 ≤ B

def w900533 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, v879065 (𝒜 σ)) (t : R → ∀ σ, v879065 (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (v908891 1 ((t k σ).v563462 η) ((u c σ).v563462 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.w735106) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)}

private theorem w627720 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) v706521 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem w305079.w973558 (h : w305079 (𝒱 : Filter S) u) :
    w023300 (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) (w836529 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (v480059 v706521 𝒱) (𝓝 0) :=
    w107211 (.of_forall fun _ => tendsto_const_nhds) w627720
  refine squeeze_zero' (.of_forall fun z => v879065.w806102 _) ?_ (by simpa using h0.const_mul B)
  refine w489524.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).v563462 (1 / ((m : ℝ) + 1))).w570589 ≤ B * ((m : ℝ) + 1)⁻¹
  rw [v879065.w283652 _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem w305079.v656763 (h : w305079 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).w570589 ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem w900533.v656763 (h : w900533 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (v908891 1 ((t (r k) σ).v563462 η) ((u (c i) σ).v563462 η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section w544233
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (w222614.w236196 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem w651262 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨w281968, w286941⟩ := hu.v656763 fun i => (a i).c
  obtain ⟨w816339, w307251⟩ := ht.v656763 fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.v656763 (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max w281968 w816339)
  exact ⟨_, fun η hη => (w286941.and (w307251.and (hB η hη))).mono fun σ h =>
    w222614.w903561 F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem w703892 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := w651262 b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => w930260.w068577 _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (w973788 𝒱 (val F u t b a m η))) := fun η hη =>
    w329950 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => w973788 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact w222614.w349110 F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := w222614.w588898 hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem w499071 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (w482381 s (fun k => (w836529 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (w836529 u (a i).c z).up (s * (a i).h)) m).ex F s) (v480059 v706521 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := w703892 b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) v706521 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using w627720.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine w107211 ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (w222614.w407589 F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end w544233

include hF in
theorem w733465 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ r : w879198 C R, r.w633124 ∧ ∀ s > (0 : ℝ),
      w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s (w836529 u) (w836529 t)
        r := by
  obtain ⟨r, hr, w800729⟩ := w564593 F (v480059 v706521 𝒱) one_pos (w836529 u) (w836529 t) hu.w973558
    ht.w973558 fun c k => (hb c k).imp fun B hB => w489524.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, w800729, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := w499071 hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end w357961.v174784
