module

public import P.M34581
public import P.M51912
public import P.M64442
public import P.M47933
public import P.M17116
public import P.M27166
public import P.M09392
public import P.M51805

@[expose] public section

namespace w439130.v262029.w374723.w798481
open w439130.V w439130.V.w618655 w439130.V.w618655.w798481 w439130.V.w618655.Field

theorem w118543 (w727006 : w648276) (w038535 : w003633) (w742356 : w448835)
    (w652661 : w975875) (w726772 : w907043) (frames : w315431)
    (w738248 : w703689) (w683356 : w093818) (w650267 : w775391)
    (w961821 : w065694) (w990904 : w184697) (w290733 : w787850) (w982453 : w039142)
    (w729275 : w872573) (w863547 : w681193) (w003833 : w856223)
    (w927919 : w803928) (w722752 : w724341) (cover : w805485)
    (w135156 : w057562) (w342749 : w851057) : w329741 := by
  intro G G' w513829 w080602 w788802
  obtain ⟨good, hG'⟩ := w513829
  have hL := w727006 G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have w599535 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ w126701 G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((w599535 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, v074912.v602443 G^[99 ^ i] := fun i => w080602 _ (above i)
  have w733006 : ∀ i, w050735 G^[99 ^ i] := fun i => w788802 _ (above i)
  have w423175 := w038535 _ _ (lift 1 2 (by norm_num))
  have w342257 := w742356 _ _ (lift 1 2 (by norm_num))
  have w698407 := frames v665907.w729029 _ _ (lift 2 3 (by norm_num)) w423175 w342257 (w733006 2)
  have hq3 := w038535 _ _ (lift 1 3 (by norm_num))
  have w802070 := w738248 _ _ (lift 3 4 (by norm_num)) hq3 w698407
  have w748074 := w961821 v878938.w448752 _ _ (lift 4 5 (by norm_num)) w802070
    (w683356 _ _ (lift 1 4 (by norm_num))) (w650267 _ _ (lift 1 4 (by norm_num)))
  have w444282 := w290733 w990904 _ _ (lift 5 6 (by norm_num)) w748074
  have w294317 := w003833 _ _ (lift 5 6 (by norm_num)) (w863547 _ _ (lift 4 5 (by norm_num)) (sz 4))
  have w347094 := w726772 _ _ (lift 2 3 (by norm_num)) (sz 2) w423175
  have w827047 := w722752 _ _ (lift 3 4 (by norm_num)) (sz 3) w347094 w698407
  have w624778 := w135156 w874488.w716125 w874488.w184405 _ _ (top 4 (by norm_num)) (sz 4)
    (w652661 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) w827047
  exact ⟨frames v665907.w729029 _ _ (top 2 (by norm_num)) w423175 w342257 (w733006 2), w290733 w990904 _ _ (top 5 (by norm_num)) w748074,
    w982453 _ _ (top 4 (by norm_num)) w802070, w729275 _ _ (top 5 (by norm_num)) (w982453 _ _ (lift 4 5 (by norm_num)) w802070),
    w927919 _ _ (top 6 (by norm_num)) w294317 w444282, w342749 w850248.w130639 w850248.w122785 G' w624778⟩

end w439130.v262029.w374723.w798481
