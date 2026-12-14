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
    w180619 r (fun j => w745815 (x j)) (fun j => w745815 (x j))
      fun j j' => w142571.w401833 I (x j) (x j') := by
  have hP : ∀ j, w338030 I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, w545084, ξ₁, h₀, h₁⟩ := w777249 (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else w545084
  have hL : ∀ j, c.w143928 (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := w181814 c
  refine w418537 F n c.e c.w126749 hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).w401833 (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).w745815 _) fun _ => (hP _).w745815 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, w694117 ((w928243 I j (w745815 (x p.1) p.2.1)).up s)
      (((w890221 (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).v663963 R.e) :=
    fun p => (R.w118672 ((hL p.1).w745815 p.2.1.2) ((hP p.1).w745815 _).1.1).up
  exact (w519740 F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (w361295 F R.e 1 1 _ _ m)

theorem w375746.add (I I' : Finset w656522) (x x' : w142571 w656522) (hx : w338030 I x) (hx' : w338030 I' x')
    (hd : Disjoint I I') :
    w180619 r (fun j => w745815 (![x, x', x.add x'] j)) (fun j => w745815 (![x, x', x.add x'] j))
      !![w142571.w401833 I x x, 0, w142571.w401833 I x x;
        0, w142571.w401833 I' x' x', w142571.w401833 I' x' x';
        w142571.w401833 I x x, w142571.w401833 I' x' x',
        w142571.w401833 I x x + w142571.w401833 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := w777249 hx hx hx.w047643
  obtain ⟨c', w005195, -, w474137, -⟩ := w777249 hx' hx' hx'.w047643
  obtain ⟨n, hR, hn⟩ := w181814 c
  obtain ⟨n', hR', hn'⟩ := w181814 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, w745815 z 0 = w142571.v665726 := fun _ => ite_eq_left le_rfl
  have w815496 : ∀ t y, w745815 (![x, x', x.add x'] t) y =
      (w745815 x (y * α t)).add (w745815 x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, w020905, w721492]
  refine w418537 F (fun j => v569708 (n j) (n' j)) (v569708 c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => v569708 (α t • ξ) (α' t • w005195)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [w417346, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.w126749 p
  · exact c'.w126749 p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (w474137.nonneg p)
  · rw [w384947, hξ.w401833 hξ hx hx, w474137.w401833 w474137 hx' hx']
    simp only [w417346, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [w815496]
  refine w822658 (h (I ∪ I') _ _ m (fun _ => (hx.w745815 _).add (hx'.w745815 _))
    fun _ => (hx.w745815 _).add (hx'.w745815 _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (w111686 F hd
    (fun k => ⟨(w745815 x ((b k).2.1 * α (b k).1), w745815 x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(w745815 x ((a i).2.1 * α (a i).1), w745815 x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.w745815 _, hx'.w745815 _⟩) (fun _ => ⟨hx.w745815 _, hx'.w745815 _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, w694117 (((w928243 I j (w745815 x (p.2.1 * α p.1))).mul
      (w928243 I' j (w745815 x' (p.2.1 * α' p.1)))).up s) e ∧ w694117 e (((w890221 (v569708 (n j) (n' j)) j
      ((p.2.1 : ℝ) • v569708 (α p.1 • ξ) (α' p.1 • w005195))).up s).v663963
      ((R.e.prodCongr R'.e).trans (w455563 (n j) (n' j)))) := fun p s => by
    rw [w635452, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.w956268 R' (hξ.w745815 (mul_nonneg p.2.1.2 (hα p.1).1))
      (w474137.w745815 (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.w745815 _).1.1 (hx'.w745815 _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE w745764 using hS
  have hQ := (w519740 F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((w519740 F one_pos (fun k => w745764 (b k) _) (fun i => w745764 (a i) _) m).trans
      (w361295 F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end w357961.v174784
