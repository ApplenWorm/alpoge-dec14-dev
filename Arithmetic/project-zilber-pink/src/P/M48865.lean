module

public import P.M03774
import P.M85290

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260 w633356
open Flat (w844658)

theorem w694003 {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem w255350 (F : Flat) (a : w930260) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ w844658 fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.w488279 fun x => if c v₀ (x v₀) = e i then a.T x else 0).w830936 F / G) ≤
      Real.exp (a.w830936 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [w385255]; exact hG.trans_le h
  have key := w633356.w729870 (S := S) (m₀ := i₀) F.tov412880 a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (w819932 F.tov412880 a.y).w230113 (T := a.T) (w138794 (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := w694003 hG (by rwa [w385255]) hs
    simp only [w830936, w488279, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [w726478 h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have w573381 (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((w573381 u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (w573381 v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [w573381 v₀ h₀]
  · intro z hz v
    rw [w726478 h₀] at hz
    split_ifs at hz with w026446 w961853 <;> try exact absurd rfl hz
    split_ifs with w651042
    · rw [w026446.1 v w651042, ← w961853]; exact hc _ hz v w651042 v₀ h₀
    · exact w026446.2 v w651042

end w357961.v174784.w190916
