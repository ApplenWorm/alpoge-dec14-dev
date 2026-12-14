import P.M68290
import P.M61036
import P.M84446

noncomputable section

open MvPolynomial w341306 w675311.w785506 w675311.w335229 w675311.w124916 w740347.w196953.J

namespace w675311.G

theorem w470568 : w369354 → w147839 := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (v288669 N K), ∃ J', (∃ I ∈ 𝓘, v405209 K I J) → J' ∈ 𝓘 ∧ v405209 K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, v405209 K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.w424436.v939934 f' g'
  rw [w809269.w319400] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, w809269.v481252 φ f, g⟩

end w675311.G
