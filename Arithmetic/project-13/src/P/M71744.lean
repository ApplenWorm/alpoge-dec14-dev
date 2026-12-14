import P.M04525

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

private theorem w355609 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.v663963 a).w530411 (X'.v663963 a') = v747052.Sub.v663963 (Matrix.fromBlocks a 0 0 a') (X.w530411 X') :=
  v747052.Sub.ext fun x => by
    simp only [v747052.Sub.w509559, v747052.Sub.v205885, w458368, w237600, add_zero, zero_add]
    rfl

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} (w721986 : w419459 (ω := ω) B) (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def w842399 (S : B.M.Sub ι) : A.M.Sub (ι × w209440 F) :=
  v746865.w373349 (w123174 ω e ι) (v746865.w550236 (w721986.st.e ι S) (w721986.st.e ι S))

omit [Fintype κ] in
private theorem w107198 :
    v747052.Sub.v663963 (w837720 ℚ (w123174 ω e ι)) (⊥ : A.M.Sub (ι × w209440 F)) = ⊥ := by
  classical
  exact v747052.Sub.v751309 (by rw [← w748890.v146168, w157135, w748890.v719688])

omit [Fintype κ] in
private theorem w051281 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    v747052.Sub.map (w837720 ℚ (w123174 ω e ι)) Z =
        v747052.Sub.v663963 (w837720 ℚ (w777443 ω e ι)) Z := by
  classical
  exact v747052.Sub.w922803 (by rw [← w748890.v146168, w992837, w748890.v719688])
    (by rw [← w748890.v146168, w157135, w748890.v719688]) Z

private theorem w596635 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    v746865.w550236 (v746865.w373349 t X) (v746865.w373349 t X) =
        v746865.w373349 (Matrix.fromBlocks t 0 0 t) (v746865.w550236 X X) := by
  dsimp only [v746865.w550236, v746865.w373349]
  rw [w748890.w969091, v747052.Sub.w264154]

theorem w590100 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    w842399 w721986 e (S.map (v341367 t) : B.M.Sub κ) =
        v746865.w373349 (w544267 e t) (w842399 w721986 e S) := by
  unfold w842399
  rw [w721986.st.map, w835620.w017457 ω w721986.b_eq, ← w748890.w325085,
      ← w018291,
    w748890.w325085]
  exact congrArg _ (w596635 _ _)

theorem w420649 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    w842399 w721986 e (S.map (w837720 F t) : B.M.Sub κ) =
        v746865.w373349 (w499643 (w209440 F) t) (w842399 w721986 e S) := by
  have h : (w837720 F t : Matrix κ ι F) = v341367 (w837720 (𝓞 F) t) := by ext; simp [v341367, w837720]
  rw [h, w590100, w961837]

theorem w586194 (f : ι ≃ κ) (S : B.M.Sub ι) :
    w842399 w721986 e (S.map (w223589 F f) : B.M.Sub κ) =
      v746865.v639631 (f.prodCongr (Equiv.refl (w209440 F))) (w842399 w721986 e S) := by
  rw [← w835620.w886869, w420649, w835620.w829015, v746865.w373349,
    w835620.w886869]

theorem w110228 (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    w842399 w721986 e (S.v663963 (w837720 F t) : B.M.Sub ι) =
      v747052.Sub.v663963 (w837720 ℚ (w499643 (w209440 F) t)) (w842399 w721986 e S) := by
  classical
  have hV := w018291 ω e (w837720 (𝓞 F) t)
  rw [w255576, w961837] at hV
  have hN : Matrix.fromBlocks (w499643 (Fin (finrank ℚ F)) t) 0 0 (w499643 (Fin (finrank ℚ F)) t) *
      w777443 ω e ι = w777443 ω e κ * w499643 (w209440 F) t := by
    calc _ = w777443 ω e κ * (w123174 ω e κ * Matrix.fromBlocks
          (w499643 (Fin (finrank ℚ F)) t) 0 0
            (w499643 (Fin (finrank ℚ F)) t)) * w777443 ω e ι := by
          rw [← Matrix.mul_assoc, w157135, Matrix.one_mul]
      _ = w777443 ω e κ * w499643 (w209440 F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, w992837,
              Matrix.mul_one]
  unfold w842399
  dsimp only [v746865.w550236, v746865.w373349]
  rw [w721986.st.comap, w835620.w744062, w355609, ← w748890.w969091,
      w051281,
    w051281, v747052.Sub.v915491, v747052.Sub.v915491, ← w748890.v146168, ← w748890.v146168, hN]

theorem w695420 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    w842399 w721986 e (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : B.M.Sub κ)) =
      v746865.v569334 (w544267 e t) (w842399 w721986 e S) := by
  have hX : w721986.st.e ι (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : B.M.Sub κ)) =
      v746865.v569334 (v110816 ω t) (w721986.st.e ι S) := by
    rw [map_inf, w721986.st.comap, map_bot, w835620.w017457 ω w721986.b_eq]
    rfl
  have w512847 : v746865.w550236 (v746865.v569334 (v110816 ω t) (w721986.st.e ι S))
      (v746865.v569334 (v110816 ω t) (w721986.st.e ι S)) =
      v746865.v569334 (w123174 ω e κ * Matrix.fromBlocks (v110816 ω t) 0 0 (v110816 ω t))
        (v746865.w550236 (w721986.st.e ι S) (w721986.st.e ι S)) := by
    dsimp only [v746865.w550236, v746865.v569334]
    rw [w748890.v146168, ← v747052.Sub.v915491, w107198,
      w748890.w969091, w748890.w578509]
  unfold w842399
  rw [hX, w512847, w018291, w748890.w228437]

theorem w388026 (S : B.M.Sub ι) : w322504.w553964 (w842399 w721986 e S) =
    2 * (finrank ℚ F : ℝ) * w322504.w553964 S := by
  have h := w322504.w361357 (w837720 ℚ (w123174 ω e ι)) (v746865.w550236 (w721986.st.e ι S) (w721986.st.e ι S))
  rw [w107198, inf_bot_eq, w322504.w629957, add_zero, w322504.w008455, w721986.st.w553964,
    Fintype.card_fin] at h
  rw [w842399, v746865.w373349, ← h]
  ring

theorem w405565 {S : B.M.Sub ι} (hS : B.v968609 S) : A.v968609 (w842399 w721986 e S) :=
  v746865.w807091 _ (v746865.w999643 (w721986.word ι S hS) (w721986.word ι S hS))

end w750358

end w439130.w906888
