import P.M86938
import P.M05918
import P.M04758
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix w023594

theorem w730204 (w419095 : w926680.w190434) : w769723 := fun m => by
  choose c hc using w434988 w419095 m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 ⟨Q₀, q0, w087246⟩ => ?_⟩
  obtain ⟨g, w656176, U, Z, z, k⟩ := hc (v201174 a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 w911673 h7 w376869 w004267 ⟨Q₀, w401246.1 q0, w087246.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ w810138.w499241 g, w810138.w040329 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := w038768 (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (w401246.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, w656176, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 w042049 w182631 w682313 w734003 w868376 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, w560602, w531508⟩ := k Q j e B (w401246.1 p1) p2 ((eq_neg_of_add_eq_zero_left w042049).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := w182631 i; ⟨a, b, c, d, f, g, h⟩) w682313 w734003 w868376
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact w560602, by exact_mod_cast w531508⟩
end w581521.w569026
