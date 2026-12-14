module

public import P.M42797
public import P.M80161
import P.M15442
import P.M78612

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open w011344

variable {F : Flat} {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w375746 F r)
include h

theorem w375746.v113546 (I : Finset w656522) (x : Bool → w142571 w656522) (hx : ∀ j, (x j).v887503)
    (hc : w142571.w882850 I (x false) (x true)) :
    w180619 r (fun j => w745815 (x j)) (fun j => w745815 (x j)) fun j j' => w142571.w401833 I (x j) (x j') := by
  have hon : ∀ o, w338030 I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : w150768 I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.w143928 (x o) (ξ o) := by
    obtain ⟨c, ξ, w005195, h₀, h₁⟩ := w777249 (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ w005195, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := w181814 c
  refine w418537 F n c.e c.w126749 hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).w401833 (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨w745815 (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨w745815 (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).w745815 _) fun i => (hon _).w745815 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have w118672 : ∀ o (y : ℝ≥0), w694117 (w928243 I j (w745815 (x o) y)) ((w890221 (n j) j ((y : ℝ) • ξ o)).v663963 R.e) :=
    fun o y => R.w118672 ((hξ o).w745815 y.2) ((hon o).w745815 y).1.1
  exact (w519740 F one_pos (fun k => (w118672 _ _).up _) (fun i => (w118672 _ _).up _) m).trans
    (w361295 F R.e 1 1 (fun k => (w890221 (n j) j _).up _) (fun i => (w890221 (n j) j _).up _) m)

theorem w375746.add (I I' : Finset w656522) (x x' : w142571 w656522) (hx : w338030 I x) (hx' : w338030 I' x') (hd : Disjoint I I') :
    w180619 r (fun j => w745815 (![x, x', x.add x'] j)) (fun j => w745815 (![x, x', x.add x'] j))
      !![w142571.w401833 I x x, 0, w142571.w401833 I x x;
        0, w142571.w401833 I' x' x', w142571.w401833 I' x' x';
        w142571.w401833 I x x, w142571.w401833 I' x' x', w142571.w401833 I x x + w142571.w401833 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := w777249 hx hx hx.w047643
  obtain ⟨c', w005195, -, w474137, -⟩ := w777249 hx' hx' hx'.w047643
  obtain ⟨n, hR, hn⟩ := w181814 c
  obtain ⟨n', hR', hn'⟩ := w181814 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → w142571 w656522 × w142571 w656522 := fun o y => (w745815 x (y * α o), w745815 x' (y * α' o))
  have hz : ∀ o y, w338030 I (z o y).1 ∧ w338030 I' (z o y).2 := fun o y => ⟨hx.w745815 _, hx'.w745815 _⟩
  have w081924 : ∀ o y, (z o y).1.add (z o y).2 = w745815 (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : w142571 w656522, w745815 w 0 = w142571.v665726 := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, w020905, w721492]
  refine w418537 F (fun j => v569708 (n j) (n' j)) (v569708 c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => v569708 (α o • ξ) (α' o • w005195)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [w417346]
    exacts [c.w126749 p, c'.w126749 p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [w417346]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [w417346]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (w474137.nonneg p)]
  · rw [w384947, hξ.w401833 hξ hx hx, w474137.w401833 w474137 hx' hx']
    simp only [w417346, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨w745815 (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨w745815 (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => w081924 _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => w081924 _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (w822658 (by simpa only [w081924] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (w111686 F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have w118672 : ∀ o (y : ℝ≥0), ∃ e, w694117 ((w928243 I j (z o y).1).mul (w928243 I' j (z o y).2)) e ∧
      w694117 e ((w890221 (v569708 (n j) (n' j)) j ((y : ℝ) • v569708 (α o • ξ) (α' o • w005195))).v663963
        ((R.e.prodCongr R'.e).trans (w455563 (n j) (n' j)))) := fun o y => by
    rw [w635452, smul_smul, smul_smul]
    exact R.w956268 R' (hξ.w745815 (mul_nonneg y.2 (hα o).1)) (w474137.w745815 (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using w118672
  exact ((w519740 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (w519740 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (w361295 F _ 1 1 (fun k => (w890221 _ j _).up _) (fun i => (w890221 _ j _).up _) m)

end w357961.v174784
