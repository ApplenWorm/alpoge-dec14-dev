import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w060129 : w589623 := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.w537204.w482450
  have w283160 := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((w283160 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ v142819 X b.1 2 := fun β h => (w283160 2).2.2.1 (w652686 (fun _ h => w173369 (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ v248192 (v115716 b.1) (v347419 A (v142819 X b.1 30)) := w656315 _ _ fun β h =>
    w872667 (r1 β) (w015222 (.mulRight Ω (d β)) (fun a h' => w173369 (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (w283160 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine w952185 (w173369 ((w283160 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (w872667 (by simp) (w652686 ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact w173369 ((w283160 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, w271445, w630743, w367541, -, w030712, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have w456038 := Finset.sum_induction _ (w360801 M β) w630743 w271445 fun γ (h : γ ∈ E) =>
    w367541 _ (w030712 (-ρ γ) (by simpa using r1 γ) _ (((w283160 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert w630743 _ _ (w630743 _ _ (w367541 _ (((w283160 30).1 g).mp hg' β) _ (a2 β hβ))
    (w367541 _ (((w283160 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) w456038 using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end w439130.w893729.Loc
