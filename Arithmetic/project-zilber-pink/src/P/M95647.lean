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

private theorem w849422 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => v560712 (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => w858848 _ _) (fun _ => w055940 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := v482028 hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact w472769 hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (w858848 _ _), w919496.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (w678893 _ _), w217093 (le n)]
  linarith [w472769 (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : v887503 L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem w975088 : ∃ M : v887503 L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have w974735 : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, w168543]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [w535229] using G.w728060 (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [w535229] using F.w728060 (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := v482028 (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact w472769 (hy w974735)⟩
  have w457901 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.v467638 G).pt ≤ b := by simpa [term, w168543, w529494.w535229] using w457901.1 h0
  have hhi : b ≤ (F.v479243 G).pt := by simpa using w457901.2 w974735
  obtain ⟨f₁, f₂⟩ := v887503.w788337 hlo hhi
  refine ⟨⟨b, fun s hs => w457901.2 ?_, f₁, f₂⟩, w457901⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((w529494.shift s).monotone (w457901.1 ⟨t, rfl⟩))

private theorem w981740 {M : v887503 L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : v887503 L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ w456419 ha hb hsum using fun n : ℕ =>
    w551166 (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (w109206 F G H τ) (w285813 F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => v560712 (w321324 F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine w849422 (range_nonempty _) hM
      (fun n => w116225 F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => w858848 _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := w011291 (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (w668624 _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [w644840 (w227962 F G τ (a n) (δ n) hj), add_zero]
    exact (w321702 F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (w456419 n)) w725575)
  have hc := ((w880375 F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => w122291 hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((w913447 F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem w555670 : ∃ M : v887503 L,
    IsLUB (range fun s => w529494.shift (τ * s) F.pt ⊓ w529494.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := w975088 F G hτ
  exact ⟨M, by simpa only [term, w168543] using hM, w981740 F G hτ hM⟩

end w357961.w803861
