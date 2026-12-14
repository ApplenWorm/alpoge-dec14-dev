module

public import P.M58958
public import P.M86246
public import P.M79022
public import P.M25995
public import P.M27265
public import P.M44441
public import P.M78411
public import P.M16519
public import P.M00185
public import P.M28387
public import P.M57020
public import P.M25119
public import P.M84553
public import P.M01707
public import P.M47210
public import P.M93852
public import P.M75877
public import P.M32949

@[expose] public section

namespace w439130.w611278.w808686

open w439130.V.w618655 w439130.w364882

theorem w733422 : v281166.w439002 (fun g => 4 * w945527 g) w355307 := by
  intro g
  have hpos : 0 < w945527 g := by unfold w945527 w019719; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : w945527 g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact w249346 (w353744 hM h4 hle) d F hF h

def w663125 (g : ℕ) : ℕ := w272443 g * (4 * w945527 g * (4 * w945527 (g + 1)))

def w906817 (g M : ℕ) : ℕ := w610434 (v281166.w575119 w355307) (g + M)

theorem w013686 (size : ∀ G G', v383889 3 G G' → v074912.v602443 G') (hn : v074912.w862428) :
    w523190 w663125 w906817 w906817 (fun g M _ => 2 * w906817 g M) ∧
      Computable (w610434 (v281166.w575119 w355307)) :=
  (w745871 (w564485 size hn w439130.w056416.w109543) w439130.w056416.w109543 w860766 w403386 w525279 w258928
    w887866 w708419 w519904 w430125 v092244 w382079 w272443 _ _ w360186
    (v281166.w087200 w733422)).imp_right
      fun h => h v281166.w524597

theorem w668696 : Computable w663125 :=
  Primrec.nat_mul.to_comp.comp w633158 (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) w600430)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (w600430.comp Computable.succ)))

theorem w427451 (size : ∀ G G', v383889 3 G G' → v074912.v602443 G') (hn : v074912.w862428) :
    w524339 := by
  obtain ⟨h, hc⟩ := w013686 size hn
  have hb : Computable₂ w906817 := hc.comp Primrec.nat_add.to_comp
  exact ⟨w663125, w906817, w906817, fun g M _ => 2 * w906817 g M, w668696,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem w515775 : w576229 w272443 := fun g hg =>
  ⟨by unfold w272443; omega, fun M hM hdvd =>
    (w064469 g hg M hM
      ((by unfold w272443; omega : w945527 g ≤ w272443 g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end w439130.w611278.w808686
