module
public import P.M30898
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open AlgebraicGeometry w439130.V.w052580 w667230

namespace w864754
variable {k : Type} [Field k] {V : w667230 k}

def w619127 : V.w793149 := fun _ _ _ => 0

theorem w459919 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem w273727 (x : V.X) (f : V.K) : f ∈ w943580 (⊤ : V.X.IdealSheafData) x ↔ w078076 x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem w844924 (U : V.X.affineOpens) :
    w085055 (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [w273727]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem w324189 (hPL : w110534) (hCE : w686008) :
    w722998 (⊤ : V.X.IdealSheafData) (w619127 (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := w459919 x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, w844924 U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have w573381 : P.v080867 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.w118507, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [w619127, Pi.zero_apply, w573381, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end w864754

open w864754 in
theorem w139361 : w864754 := by
  intro hPL hCE w034485 k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, w512847, w137697⟩ := w034485 k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, w512847, fun w988597 w053395 w369714 w194647 w403622 w108215 => ?_⟩
  obtain ⟨C, hC⟩ := w137697 w988597 w053395 w369714 (fun _ => w619127) w194647 w403622 w108215 fun _ => w324189 hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [w619127] using hC F hr P hP T j

end w439130.v875870.w604267
