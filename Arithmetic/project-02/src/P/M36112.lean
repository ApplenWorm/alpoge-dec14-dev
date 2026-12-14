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

theorem v743419.swap {p : M.W →ₗ[K] M.W} {c c' : v174840 M} (h : v743419 p c c') : v743419 p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.v602622 ↔ p w = 0) (w433116 : ∀ w, w - p w ∈ B.v602622)
  {c c' : v174840 M} (h : v743419 p c c') (h' : v743419 p c' c')

include ker h' in
private theorem w546511 : c'.w888118 Unit B = B := by
  refine w322504.w481802 ?_ (c'.w947992 _ B).ge
  rw [w618373]
  refine iSup_le fun m => w876561 fun w hw => (ker w).2 (w136893 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := w688056.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker w433116 h h' in
private theorem w438620 {V : M.Sub Unit} (hV : B ≤ V) : c.w888118 Unit V ≤ c'.w888118 Unit V := by
  rw [w618373 c]
  refine iSup_le fun m => w876561 fun w hw => ?_
  obtain ⟨v, w573381, ht⟩ := w688056.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (w319274 ((w546511 ker h').ge.trans (c'.w419972 _ hV)) (w433116 w)) ?_
  rw [w618373]
  refine w319274 (le_iSup (fun m => ((V ⊓ v512875 c'.z m) ⊔ v512875 c'.z (m + 1)) ⊓ v512875 c'.z' (-m)) m) (w362631.2
    ⟨w688056.2 ⟨p v, w362631.2 ⟨?_, h.1 _ v w573381.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ w573381.1 (w319274 hV (w433116 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem w069475 {E : M.Sub (Fin n)} (hE : E ≤ w247121 (v512875 c.z) n N) (w745764 : E ≤ w247121 (v512875 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := w876561 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (w737068 hE).1 hw
  refine w688056.2 ⟨_, (w737068 w745764).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [w483276, w483276, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (w136893 (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (w696826 (w164950.1 (w745764 hx) i)))
      (h.1 _ _ (w696826 (w164950.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (w920194 c _ _)) (h'.2 _ _ (w920194 c' _ _))

include w433116 h in
private theorem w553111 (m : ℤ) :
    w322504.w553964 (M := M) (v512875 c.z (m + 1) ⊓ v512875 c'.z m) - w322504.w553964 (M := M) (v512875 c.z (m + 1) ⊓ v512875 c'.z (m + 1)) ≤
      w322504.w553964 (M := M) (v512875 c'.z m ⊓ B) - w322504.w553964 (M := M) (v512875 c'.z (m + 1) ⊓ B) := by
  have anti : v512875 c'.z (m + 1) ≤ v512875 c'.z m := w394216 _ (by omega)
  have h₁ : v512875 c.z (m + 1) ⊓ v512875 c'.z m ≤ v512875 c.z (m + 1) ⊓ (v512875 c'.z (m + 1) ⊔ v512875 c'.z m ⊓ B) :=
    le_inf inf_le_left (w876561 fun w hw => w688056.2 ⟨p w, h.1 _ w hw.1,
      w362631.2 ⟨Submodule.sub_mem _ hw.2 (w319274 anti (h.1 _ w hw.1)), w433116 w⟩⟩)
  have h₂ := w919496.w181751 (L := M.Sub Unit) (v512875 c.z (m + 1))
    (le_sup_left : v512875 c'.z (m + 1) ≤ v512875 c'.z (m + 1) ⊔ v512875 c'.z m ⊓ B)
  have h₃ := w322504.w863387 (v512875 c'.z (m + 1)) (v512875 c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [w322504.w230914] at h₂
  linarith [w322504.w168669 h₁]

include w433116 h in
private theorem w969697 : w322504.w553964 (M := M) (w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) n N ⊓ w247121 (v512875 c.z) n (N + 1)) -
    w322504.w553964 (w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) n (N + 1)) ≤ w322504.w553964 B := by
  let F : ℕ → ℝ := fun i => w322504.w553964 (M := M) (v512875 c'.z (N + 1 - i) ⊓ B)
  have w033192 : ∑ i : Fin n, (F (i + 1) - F i) ≤ w322504.w553964 B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [w322504.w847496 (M := M) (v512875 c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      w322504.w168669 (inf_le_right : v512875 c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ w033192
  rw [w247121, w247121, w247121, w139815, w918782, w918782, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : v512875 c.z (N - i + 1) ≤ v512875 c.z (N - i) := w394216 _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact w553111 w433116 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M)

include hg w433116 h in
private theorem w744529 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.v857391 - w322504.w553964 (lead c (n + 1) N (v762676 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) g (n + 1) N)) ≤ w322504.w553964 B := by
  have full := w936900 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) hg (N := N) (n := n)
    (by rw [w876114 c.int (by omega), bot_inf_eq]) (by rw [w129404 c.int h₁, w129404 c'.int h₁', inf_idem])
  have le : w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) (n + 1) (N + 1) ≤
      w247121 (fun m => v512875 c.z m ⊓ v512875 c'.z m) (n + 1) N ⊓ w247121 (v512875 c.z) (n + 1) (N + 1) :=
    le_inf (w332834 ((w394216 _).inf (w394216 _)) _ _) (w701747 fun _ => inf_le_left)
  have w994276 := w919496.w181751 (L := M.Sub (Fin (n + 1))) (𝔟.w324956 g (n + 1)) le
  rw [w053473 ((w570909 _ _).trans (w701747 fun _ => inf_le_left)), v762676, inf_assoc]
  simp only [w322504.w230914, v762676] at w994276 full
  linarith [w969697 (n := n + 1) (N := N) w433116 h]

include hg ker w433116 h h' in
private theorem w004555 : w919496.rel (𝔟.w467236 g c) (𝔟.w467236 g c') ≤ 2 * w322504.w553964 B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := v762676 𝔟 (fun m => v512875 c.z m ⊓ v512875 c'.z m) g (n + 1) N
  have hE : E ≤ v762676 𝔟 (v512875 c.z) g (n + 1) N := inf_le_inf_left _ (w701747 fun _ => inf_le_left)
  have w745764 : E ≤ v762676 𝔟 (v512875 c'.z) g (n + 1) N := inf_le_inf_left _ (w701747 fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ v288850 𝔟 g c := (w863920 hE).trans (w584128 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ v288850 𝔟 g c' ⊔ B :=
    (w069475 ker h h' (hE.trans (w570909 _ _)) (w745764.trans (w570909 _ _))).trans
      (sup_le_sup_right ((w863920 w745764).trans (w584128 𝔟 hg h₀' (by omega)).le) _)
  have first : w919496.rel (𝔟.w467236 g c) ((swap c).w888118 Unit (lead c (n + 1) N E)) ≤ w322504.w553964 B := by
    rw [w919496.rel, w069220, inf_eq_right.2 ((swap c).w419972 _ hS), w322504.w230914, w322504.w230914,
      v174840.w947992, v174840.w947992, w383007 𝔟 hg]
    exact w744529 w433116 h hg 𝔟 h₀ h₁ h₁'
  have second : w919496.rel ((swap c).w888118 Unit (lead c (n + 1) N E)) (𝔟.w467236 g c') ≤ w322504.w553964 B := by
    refine (w919496.w473026 (((swap c).w419972 _ hS').trans
      (w438620 ker w433116 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [w919496.rel, w069220, inf_eq_right.2 ((swap c').w419972 _ le_sup_left), w322504.w230914,
      w322504.w230914, v174840.w947992, v174840.w947992]
    linarith [w322504.w863387 (v288850 𝔟 g c') B, w322504.w847496 (M := M) (v288850 𝔟 g c' ⊓ B)]
  linarith [w919496.w668624 (𝔟.w467236 g c) ((swap c).w888118 Unit (lead c (n + 1) N E)) (𝔟.w467236 g c')]
end Projection

theorem w822391 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M) (c c' : v174840 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    w919496.v560712 (𝔟.w467236 g c) (𝔟.w467236 g c') ≤ 4 * w322504.w553964 B := by
  have compl : IsCompl A.v602622 B.v602622 :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => w680132.1 (w319274 hAB.inf_eq_bot.le (w362631.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (w039789.1 (w319274 hAB.sup_eq_top.ge trivial))⟩
  let p := A.v602622.projection B.v602622 compl
  have ker : ∀ w, w ∈ B.v602622 ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have w433116 : ∀ w, w - p w ∈ B.v602622 := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.v602622, p w ∈ S'.v602622 := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := w039789.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (w319274 e.le ha).1
  have h₁ : v743419 p c c' :=
    ⟨fun m => carry (hs m _ (by simp [v512875])) (he m).1, fun m => carry (hs m _ (by simp [v512875])) (he m).2⟩
  have h₂ : v743419 p c' c :=
    ⟨fun m => carry (hs m _ (by simp [v512875])) (he m).1.symm, fun m => carry (hs m _ (by simp [v512875])) (he m).2.symm⟩
  have h₃ : v743419 p c c := ⟨fun m => carry (hs m _ (by simp [v512875])) rfl, fun m => carry (hs m _ (by simp [v512875])) rfl⟩
  have h₄ : v743419 p c' c' := ⟨fun m => carry (hs m _ (by simp [v512875])) rfl, fun m => carry (hs m _ (by simp [v512875])) rfl⟩
  rw [w919496.w189959]
  linarith [w004555 ker w433116 h₁ h₄ hg 𝔟, w004555 ker w433116 h₂ h₃ hg 𝔟]

end w904492.w122954
end w357961
