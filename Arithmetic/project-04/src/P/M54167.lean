module
public import P.M30986
public import P.M03164
public import P.M66429
public import P.M82410
public import P.M68412

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w824918 : w140468 := by
  intro B hB F _ _ W p d _ L _ _ f a b w418967 hd hp w386718 hab w120650
  obtain ⟨hΔ, w672386, w822623, -⟩ := w418967
  have hj := w842179 hΔ w672386
  have hj' := w718211 hΔ w672386
  obtain ⟨X₀, w640087, hgen⟩ :=
    w768920 (fun _ hα => w277540 f hΔ w672386 a hα) w120650
  have w557112 := w971976 hB f hΔ w672386 hd a b w640087 hgen
  have hpos : 0 < X₀.det := w640087.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast w386718
    push_cast at this
    linarith
  have w428092 : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [w428092]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, w646646, hMp, hM⟩ :=
    w844039 f w822623 hp a b hab w640087 hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    w855438 hB f hΔ hj hj' w672386 hd hp w386718 a b w640087 hgen hY, w646646, hMp, ?_⟩
  intro w s hw w462557 hs hsab
  refine ⟨hM w s hw w462557 hs hsab, ?_⟩
  have w596092 : w698702 w (6 * p : L) = 0 := by
    have h := w870940 (w := w) (x := 6 * p) (y := M) w646646.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact w792656 hB f hΔ hj hj' w672386 hd hp w386718 a b w640087 hgen w s w596092 w462557 hs hsab

end w387988.v622112
