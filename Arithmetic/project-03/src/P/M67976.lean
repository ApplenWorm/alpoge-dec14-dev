module
public import P.M14981
public import P.M64432
public import P.M05495
public import P.M00826
public import P.M71024
public import P.M69841
public import P.M82022
public import P.M48734
public import P.M40619
public import P.M34377

public section

namespace w387988.w623502

open w387988.w113691 w387988.w897473 w387988.w233111 w439130.V.w618655

theorem w538495 : w259447 :=
  w374164 w549055 w520329

theorem w823903 (G : ℕ → ℕ) (h : w174758 G) : w254601 (G 7) :=
  w166619 w045758
    (w618493 w861345.w165410 w832963 w415680
      w242109) G h

theorem w911438.w915407 {N B : ℕ} (h : w911438 N)
    (hB : w254601 B) : w707277 (N + (B + 8) + 4) :=
  w825260 N (B + 8) h (w323864 (B + 1)
    (w123360 B (w455597 B hB)))

theorem w867937 (hP : w659881 w782069) (hH : w282977)
    (hU : w301606) : ∃ N, w707277 N := by
  obtain ⟨N, hN⟩ := (w789009 hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, w911438.w915407 (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem w849515 {G : ℕ → ℕ} (hG : Monotone G) (hF : w607234 G)
    (hD : w101778 G) (hP : w174758 G) :
    w911438 (w324887 G) ∧ w457166 (w324887 G + 7) :=
  w300809.w849515 w538495 w823903 hG hF hD hP

theorem v780606 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : w607234 G)
    (hD : w101778 G) (hP : w174758 G) :
    w295499.w911438 (G' 0) ∧ w295499.w457166 (G' 0) :=
  w300809.v780606 w538495 w823903 hL hF hD hP

theorem w948531 : w295499.w602133 :=
  w300809.w671944 w538495 w823903

theorem w915407 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : w607234 G)
    (hD : w101778 G) (hP : w174758 G) : w707277 (G' 0) := by
  have key := (w849515 hL.1.1 hF hD hP).1.w915407 (w823903 G hP)
  have h₁ := w466097 hL.1
  have h₂ := (hL.1.up (hL.1.v707039 h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ w324887 G := by
    rw [w324887, w946203]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end w387988.w623502
