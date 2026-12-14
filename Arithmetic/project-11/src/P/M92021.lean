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

private theorem w107211 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (v480059 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => w489524.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm w032132
  exact hm (hU.2.mem_nhds w032132)

def w836529 {𝒜 : S → Type} (u : C → ∀ σ, v879065 (𝒜 σ)) (c : C) (z : ℕ × S) : v879065 (𝒜 z.2) :=
  (u c z.2).v563462 (1 / (z.1 + 1))

def w305079 (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, v879065 (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).w570589 ≤ B

def w900533 (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, v879065 (𝒜 σ))
    (t : R → ∀ σ, v879065 (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (v908891 1 ((t k σ).v563462 η) ((u c σ).v563462 η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.w735106) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)}

private theorem w627720 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) v706521 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem w305079.w973558 (h : w305079 (𝒱 : Filter S) u) :
    w023300 (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) (w836529 u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (v480059 v706521 𝒱) (𝓝 0) :=
    w107211 (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using w627720.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => v879065.w806102 _) (w489524.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).w283652 hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem w305079.v656763 (h : w305079 (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).w570589 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem w900533.v656763 (h : w900533 F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (v908891 1 ((t (r k) σ).v563462 η) ((u (c i) σ).v563462 η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section w544233
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (w222614.w236196 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem w651262 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨w281968, w286941⟩ := hu.v656763 fun i => (a i).c
  obtain ⟨w816339, w307251⟩ := ht.v656763 fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.v656763 (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (w286941.and (w307251.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    w222614.w903561 F _ _ _ _ m (R := max 0 (max w281968 w816339)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem w703892 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := w651262 b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := w930260.w068577 ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (w973788 𝒱 (val F u t b a m η))) :=
    w329950 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => w973788 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ w438240 => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq w438240
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ w438240))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => w222614.w349110 F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := w222614.w588898 (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem w499071 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (w482381 s (fun k => (w836529 t (b k).c z).up (-(s * (b k).h)))
        (fun i => (w836529 u (a i).c z).up (s * (a i).h)) m).ex F s) (v480059 v706521 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := w703892 b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) v706521 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using w627720.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine w107211 ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (w222614.w407589 F _ _ _ _ m hF hs _).symm

end w544233

include hF in
theorem w733465 (hu : w305079 (𝒱 : Filter S) u) (ht : w305079 (𝒱 : Filter S) t)
    (hb : w900533 F (𝒱 : Filter S) u t) : ∃ r : w879198 C R, r.w633124 ∧ ∀ s > (0 : ℝ),
      w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s (w836529 u) (w836529 t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have w286148 (c k) : ∃ B : ℝ, ∀ᶠ z in (v480059 v706521 𝒱 : Filter (ℕ × S)),
      (v908891 1 (w836529 t k z) (w836529 u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, w489524.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := w564593 F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱) one_pos (w836529 u) (w836529 t)
    hu.w973558 ht.w973558 w286148
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := w499071 hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end w357961.v174784
