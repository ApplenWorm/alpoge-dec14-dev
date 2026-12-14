import P.M14962
import P.M49916
import P.M11767
import P.M94391

namespace w439130.w285463

theorem w397653 : w376205 := v240138.w031855 v240138.w803362

theorem w098485 : w328296 := w619867 w438591 w397653

theorem w871127 (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.w236986 + P.v838020) :
    IsGLB {h | P.w850296 h} (w140487 F P) := by
  obtain ⟨N, Φ, hΦ⟩ := v452909 _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := w438591 _ _ hyp (Φ i).tow945100 _ _ _ _ _ (Φ i).w649625 (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := w397653 _ _ hyp (Φ i).tow945100 _ _ _ _ _ (Φ i).w649625 (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end w439130.w285463
