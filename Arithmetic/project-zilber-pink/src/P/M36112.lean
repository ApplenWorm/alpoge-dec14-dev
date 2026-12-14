module
public import P.M64867
public import P.M50206

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

def v743419 (p : M.W →ₗ[K] M.W) (c c' : v174840 M) : Prop :=
  (∀ m, ∀ w ∈ (v512875 c.z m).v602622, p w ∈ (v512875 c'.z m).v602622) ∧ ∀ m, ∀ w ∈ (v512875 c.z' m).v602622, p w ∈ (v512875 c'.z' m).v602622

theorem v743419.swap {p : M.W →ₗ[K] M.W} {c c' : v174840 M} (h : v743419 p c c') : v743419 p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem w129727 {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    w322504.w553964 U - w322504.w553964 (U ⊓ X) ≤ w322504.w553964 Y - w322504.w553964 (X ⊓ Y) := by
  have := w322504.w863387 U X; have := w322504.w863387 X Y
  have := w322504.w367611.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem w320774 {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    w322504.w553964 (J ⊓ X) - w322504.w553964 (J ⊓ Y) ≤ w322504.w553964 X - w322504.w553964 Y := by
  have := w129727 (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.v602622 ↔ p w = 0) (w433116 : ∀ w, w - p w ∈ B.v602622)
  {c c' : v174840 M} (h : v743419 p c c') (h' : v743419 p c' c')

include h in
private theorem w676313 (m : ℤ) (w : M.W) : p (v780494 c m w) = v780494 c' m (p w) := by
  have hc : ∀ l, v780494 c' l (p (v780494 c l w)) = p (v780494 c l w) := fun l =>
    w942929 (h.1 l _ (w719578 c l w)) (h.2 (-l) _ (w920194 c l w))
  conv_rhs => rw [← w710407 c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, w720777 c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [w790859, w570744, hm]

include ker w433116 h h' in
private theorem w438620 {V : M.Sub Unit} (hV : B ≤ V) : c.w888118 Unit V ≤ c'.w888118 Unit V := by
  have hB : B ≤ c'.w888118 Unit V := w876561 fun b hb => by
    rw [← w710407 c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have w172686 : v780494 c' m b ∈ B.v602622 := (ker _).2 (by rw [w676313 h', (ker b).1 hb, map_zero])
    simpa only [w128075] using w985726 (w319274 hV w172686) (w719578 c' m b)
  have w119351 : ∀ a ∈ V.v602622, p a ∈ V.v602622 := fun a ha => by simpa using sub_mem ha (w319274 hV (w433116 a))
  rw [w618373 c V]
  refine iSup_le fun m => w876561 fun w hw => ?_
  obtain ⟨hw1, w503105⟩ := w362631.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := w039789.1 hw1
  obtain ⟨w611282, ham⟩ := w362631.1 ha
  have w554065 : a + b ∈ (v512875 c.z m).v602622 := add_mem ham (w319274 (w394216 c.z (by omega)) hb)
  have e : a + b = v780494 c m a := by
    rw [← w942929 w554065 w503105, map_add, (w319508.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (v780494 c m a) (p (v780494 c m a))]
  refine add_mem (w319274 hB (w433116 _)) ?_
  rw [w676313 h]
  exact w985726 (w119351 a w611282) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem w069475 {E : M.Sub (Fin n)} (hE : E ≤ w247121 (v512875 c.z) n N) (w745764 : E ≤ w247121 (v512875 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := w876561 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (w737068 hE).1 hw
  refine w688056.2 ⟨w483276 c' n N x, (w737068 w745764).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [w483276, w483276, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, w676313 h, w676313 h', sub_self])

include w433116 h in
private theorem w553111 (m : ℤ) :
    w322504.w553964 (M := M) (v512875 c.z (m + 1) ⊓ v512875 c'.z m) - w322504.w553964 (M := M) (v512875 c.z (m + 1) ⊓ v512875 c'.z (m + 1)) ≤
      w322504.w553964 (M := M) (v512875 c'.z m ⊓ B) - w322504.w553964 (M := M) (v512875 c'.z (m + 1) ⊓ B) := by
  have hs : v512875 c'.z (m + 1) ≤ v512875 c'.z m := w394216 c'.z (by omega)
  have := w129727 (U := v512875 c.z (m + 1) ⊓ v512875 c'.z m) (X := v512875 c'.z (m + 1)) (Y := v512875 c'.z m ⊓ B)
    (w876561 fun w hw => w688056.2 ⟨p w, h.1 (m + 1) w (w362631.1 hw).1,
      w362631.2 ⟨sub_mem (w362631.1 hw).2
        (w319274 hs (h.1 (m + 1) w (w362631.1 hw).1)), w433116 w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include w433116 h in
private theorem w969697 : w322504.w553964 (M := M) (w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) n N ⊓ w247121 (v512875 c.z) n (N + 1)) -
    w322504.w553964 (w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) n (N + 1)) ≤ w322504.w553964 B := by
  let f : ℕ → ℝ := fun i => w322504.w553964 (M := M) (v512875 c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, w322504.w553964 (M := M) (v512875 c.z (N - i) ⊓ v512875 c'.z (N - i) ⊓ v512875 c.z (N + 1 - i)) -
      w322504.w553964 (M := M) (v512875 c.z (N + 1 - i) ⊓ v512875 c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (v512875 c'.z _),
      inf_eq_right.2 (w394216 c.z (by omega : N - i ≤ N - i + 1))]
    linarith [w553111 w433116 h (N - i)]
  simp only [w247121, w139815, w918782, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ w322504.w553964 B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (w322504.w367611.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M)

include hg w433116 h in
private theorem w744529 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.v857391 - w322504.w553964 (lead c (n + 1) N (v762676 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) g (n + 1) N)) ≤ w322504.w553964 B := by
  have hΓ : Antitone fun m => v512875 c.z m ⊓ v512875 c'.z m := fun a b hab =>
    inf_le_inf (w394216 _ hab) (w394216 _ hab)
  have hS : v762676 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) g (n + 1) N ≤ w247121 (v512875 c.z) (n + 1) N :=
    (w570909 𝔟 _).trans (w701747 fun _ => inf_le_left)
  have e := w936900 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) hg (n := n) (N := N)
    (by simp only [w876114 c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [w129404 c.int h₁, w129404 c'.int h₁', inf_top_eq])
  have := w320774 (𝔟.w324956 g (n + 1))
    (le_inf (w332834 hΓ (n + 1) N) (w701747 (s' := v512875 c.z) fun _ => inf_le_left))
  have := w969697 w433116 h (n := n + 1) (N := N)
  rw [w053473 hS]
  simp only [v762676, inf_assoc] at e this ⊢
  linarith

include hg ker w433116 h h' in
private theorem w004555 : w919496.rel (𝔟.w467236 g c) (𝔟.w467236 g c') ≤ 2 * w322504.w553964 B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := w744529 w433116 h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← w383007 𝔟 hg c] at hlg
  set E := v762676 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) g (2 * R + 1) R
  have hE : E ≤ w247121 (v512875 c.z) (2 * R + 1) R :=
    (w570909 𝔟 _).trans (w701747 fun _ => inf_le_left)
  have w745764 : E ≤ w247121 (v512875 c'.z) (2 * R + 1) R :=
    (w570909 𝔟 _).trans (w701747 fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ v288850 𝔟 g c := by
    rw [← w584128 (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact w863920 (inf_le_inf_left _ (w701747 fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ v288850 𝔟 g c' := by
    rw [← w584128 (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact w863920 (inf_le_inf_left _ (w701747 fun _ => inf_le_right))
  replace hG' := (w069475 ker h h' hE w745764).trans (sup_le_sup_right hG' B)
  rw [w069220, w069220]
  have hY := ((swap c).w419972 Unit hG').trans
    (w438620 ker w433116 h.swap h'.swap le_sup_right)
  have h1 := w320774 ((swap c).w888118 Unit (v288850 𝔟 g c)) ((swap c').w419972 Unit
    (le_sup_left : v288850 𝔟 g c' ≤ v288850 𝔟 g c' ⊔ B))
  have h2 := w322504.w367611.monotone (le_inf ((swap c).w419972 Unit hG) hY)
  have h3 := w322504.w863387 (v288850 𝔟 g c') B
  have h4 : 0 ≤ w322504.w553964 (v288850 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [v174840.w947992] at h1 h2
  rw [w919496.rel, w322504.w230914, w322504.w230914, v174840.w947992]
  linarith

end Projection

theorem w822391 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M) (c c' : v174840 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    w919496.v560712 (𝔟.w467236 g c) (𝔟.w467236 g c') ≤ 4 * w322504.w553964 B := by
  obtain ⟨p, w840784, ker, w433116⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.v602622, p a = a) ∧
      (∀ w, w ∈ B.v602622 ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.v602622 := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => w690527.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.v602622, p w ∈ S'.v602622 := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := w039789.1 hw
    rw [map_add, (ker b).1 (w362631.1 hb).2, add_zero, w840784 a (w362631.1 ha).2]
    exact w319274 hS' ha
  have h1 := w004555 ker w433116
    ⟨fun m => key m _ (by simp [v512875]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [v512875]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [v512875]) _ inf_le_left,
      fun m => key m _ (by simp [v512875]) _ inf_le_left⟩ hg 𝔟
  have h2 := w004555 ker w433116
    ⟨fun m => key m _ (by simp [v512875]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [v512875]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [v512875]) _ inf_le_left,
      fun m => key m _ (by simp [v512875]) _ inf_le_left⟩ hg 𝔟
  have hm := w322504.w863387 (𝔟.w467236 g c) (𝔟.w467236 g c')
  rw [w919496.rel, w322504.w230914, w322504.w230914] at h1 h2
  rw [inf_comm] at h2
  rw [w919496.v560712, w322504.w230914, w322504.w230914]
  linarith

end w904492.w122954
end w357961
