module

public import P.M56139
import P.M61121
import P.M45841
import P.M33696

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w803861
open v887503 w529494 w919496
variable {L : Type*} [Lattice L] [w529494 L]

private theorem w849422 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => v560712 (J n) M) atTop (𝓝 0) := by
  have w973739 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => w858848 ..) (fun _ => w055940 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', w236329, val'⟩ := v482028 supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact w472769 (lub.1 hx)⟩
  obtain rfl := lub.unique w236329
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (w678893 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, w305471, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(w973739 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [w217093 (le n)]
  linarith [w557622 x (J n), w858848 (J n) x]

variable (F G : v887503 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem w975088 : ∃ M : v887503 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.v479243 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.w728060 (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [w535229] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.w728060 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [w535229] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := v482028 (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.v479243 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact w472769 (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := w788337 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((w529494.shift r).monotone (lub.1 (mem_range_self s)))

private theorem w981740 {M : v887503 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : v887503 L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have w641148 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos w484530 start stop sum using fun n : ℕ =>
    w551166 (w109206 F G H τ) (w285813 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => v560712 (w321324 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine w849422 (range_nonempty _) hM (fun n => w116225 F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => w858848 ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [w641148.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n w278090 one
    obtain ⟨j, hj, w305471⟩ := w011291 (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (w895721 _ (w227962 F G τ _ _ hj)).trans ((w321702 F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (w305471.trans (w484530 n)) w725575
  have bound := ((w880375 F G H τ).comp w641148).add small
  refine le_of_forall_pos_le_add fun ε hε => w122291 lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (w913447 F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem w555670 : ∃ M : v887503 L,
    IsLUB (range fun s => w529494.shift (τ * s) F.pt ⊓ w529494.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (w975088 F G hτ).imp fun _ hM => ⟨hM, w981740 F G hτ hM⟩

end w357961.w803861
