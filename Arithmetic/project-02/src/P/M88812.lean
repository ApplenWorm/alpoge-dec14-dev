import P.M00388
noncomputable section
namespace w439130.w618655
open MvPolynomial w155241

theorem w149707 : w333553 := by
  rintro w177507 SL ⟨G, hG, L⟩
  exact {
    pure := w072181 L
    not := w940758 hG L
    and := w015627 hG L
    or := w818596 hG L
    imp := w521186 hG L
    iff := w858054 hG L
    w342952 := fun w513829 h => w679653 hG L w513829 (h _ (Hom.v866576 _ _) fun p => p.2)
    w568832 := fun w513829 h => w450200 hG L w513829 (h _ (Hom.v866576 _ _) fun p => p.2)
    w316352 := fun hn h => w593976 hG L hn (h _ (Hom.v866576 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (w743064 hn))
    w605090 := fun hn h => w357973 hG L hn (h _ (Hom.v866576 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (w743064 hn))
    w691976 := w533542 hG L
    w620906 := w140629
    w922488 := fun h => w118133 hG L (h _ (Hom.w642841 _ _) (fun _ x => x.2) (w781793 L _))
    w416830 := fun h => w544195 hG L (h _ (Hom.w642841 _ _) (fun _ x => x.2) (w781793 L _))
    w194671 := fun h => w281154 hG L (h _ (Hom.w642841 _ fun _ => Unit) (fun _ x => x.2 ()) (w269546 L))
    w846684 := fun h => w523538 hG L (h _ (Hom.w642841 _ fun _ => Unit) (fun _ x => x.2 ()) (w269546 L))
    given := w424803 hG L
    w007362 := w037660 hG L
    var := w781793 L
    zero := w443779 hG L
    subst := w066531 hG L SL
    w118672 := w888187 w177507 }

end w439130.w618655
