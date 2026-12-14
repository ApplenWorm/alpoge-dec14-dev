import P.M44110
import P.M11882
import P.M78089

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w932966
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w455338 (hV : w994447) (w799734 : w922522) : w932966 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, w138005, -, -, -, w479898, w975856, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz w512847 hp
  have w333658 : 0 ≤ z α := S.w261875 _ hz
  obtain ⟨g, hg⟩ := w138005 (Z α) (z α) π w512847 w333658
  obtain ⟨fL, lL, w444354, hL⟩ := S.w260177 (z α) hz j
  obtain ⟨y, w971534, w738747, ny, ly⟩ := w352097.w317189 d (fL.v481252 g) ξ
  refine ⟨y, w971534, ly _ (w352097.w028290 lL g), ?_, ?_⟩
  · rw [d.w316874 g fL] at w738747
    exact w738747.trans (mul_le_mul_of_nonneg_left w444354 ξ.coe_nonneg)
  intro P hP E hE
  have w323015 := S.w870895 P hP
  obtain ⟨w465394, w076856, w110802⟩ := hL P hP
  have loc : Loc (w080701.v339805 (z α) 0) := ⟨_, w080701.w131669 (z α) 0⟩
  have h1 := w975856 _ _ _ _ w076856 (fun _ => loc) g
  have hoff : w932892 (w060389 g fun _ : Unit => w080701.v339805 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold w932892 w060389
    simpa using hg
  have w860464 := w479898 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (w024046.only α)
  have w305471 := w799734 S (fun _ : Unit => Z α) P (fun u => w205776 g (w465394 u)) (E ∘ w024046.only α)
      (S.w004169 + π) p
    (Pi.single ((), j) 1) hP w860464 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at w305471
  have w180622 : g • S.ζ P w465394 (Pi.single ((), j) 1) =
      S.ζ P (fun u => w205776 g (w465394 u)) (Pi.single ((), j) 1) :=
    w323015.w163620 w465394 _ g w076856.1
  have w846178 : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ w024046.only α) (Pi.single ((), j) 1) :=
    w024046.w453227 w323015 hE.1 (α, j) 1
  have w942729 : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← w323015.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j)) =
      ξ • (A.res P).v481252 g (A.w420401 P (S.lift (z α) j)) := by
    rw [v746865.w817772, v746865.w925127]
  have t1 : dist (A.w420401 P y) (A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j))) ≤ 2 :=
    ((v746865.w586893 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).v481252 g (A.w420401 P (S.lift (z α) j)))
      (g • S.ζ P w465394 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [w058570.v050755, ((A.res P).w342734 g).dist_eq]
    exact w110802
  have t2 : dist ((A.res P).v481252 g (A.w420401 P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.w176568 (S.w004169 + π + p) := by
    rw [w846178]
    calc _ ≤ dist ((A.res P).v481252 g (A.w420401 P (S.lift (z α) j)))
          (g • S.ζ P w465394 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P w465394 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ w024046.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.w176568 (S.w004169 + π + p) := by
          exact add_le_add iso (by rw [w180622]; exact w305471)
  calc dist (A.w420401 P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.w420401 P y) (A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j))) +
        dist (A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.w176568 (S.w004169 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, w942729, w903466.v039638]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.w176568 (S.w004169 + π + p)) + 2 := by ring

theorem w536880 : w846810 := fun hV _ w799734 _ => w455338 hV w799734

end w439130.E.v208099.w727035.w932966
