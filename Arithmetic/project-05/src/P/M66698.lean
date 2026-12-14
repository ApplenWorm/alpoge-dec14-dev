module
public import P.M98159
public import P.M09577
public import P.M89428
public import P.M37546
public import P.M65691
public import P.M45630
public import P.M34003
public import P.M18106
public import P.M86174
public import P.M16132
public import P.M84592
public import P.M98699
public import P.M46869
public import P.M41791
public import P.M21749
public import P.M15265
public import P.M17363
public import P.M42075
public import P.M71231
public import P.M75727
public import P.M59724
public import P.M93574
public import P.M13789
public import P.M17193
public import P.M89336

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.w930355

def w391297 : ℕ → ℕ :=
  w547656 (w638529 (w781288.w720181 w681729) w251779.w212562
    w974133.w532063)

def w952583 (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  w704379 (w141935 v633830.w888053 w402889.w255616 w391297 fun b => w927159 (w491716 b))
    (fun b m => 2 * w509768 w491716 w668957 b m) d n

theorem w556843 : w551459 :=
  w754354 w182657 w738162.w595053 w531579 (w761926 w430566 w036278 w120807 w708953 w426932)
    w232753 w423590 w306854 w884864 w744171

theorem w429844 : w652623 v633830.w888053 w393822 := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  v633830.w785689 w848758 w220073 w557204 w076995 w364708 w488817 hG S hd hX
    hdb hrel

theorem w908294 : w652623 (w781288.w720181 w681729) w797187 := fun _ hG =>
  w781288.w289027 w344088 w557204 w220073 w076995 w915796
    (fun G _ h => w529608 G h) hG

theorem w856494 : w652623 w251779.w212562 w742051 := by
  intro G hG X b s Θ 𝒟 v j hX w718680 hΘ w795580 w573381 h₁ h₂
  obtain ⟨P₀, hP₀, hs, w403388⟩ :=
    w251779.w769915 w220073 w575072 w488817 v hX w718680 hΘ w795580 w573381
  obtain ⟨P, hPs, w561988, hn, hj⟩ := w251779.w588648 w509024 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs w403388
  exact ⟨P, w251779.w920146 hX hPs (hG b), w561988, hn, hj⟩

theorem w922504 {w927159 : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hV : w537669 w927159 w668957) (d n : ℕ) :
    w351061.w725609 d (1 / (n + 1)) (w952583 w927159 w668957 d n) :=
  w748080 hV w429844 (fun _ hG => w402889.w862416 w344088 hG)
    (w700111 w908294 w856494
      (w974133.w701925 w220073 w575072 w488817 fun _ => le_rfl))
    w556843 d n

end w439130.w966260.v534810
