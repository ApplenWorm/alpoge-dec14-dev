import P.M28144
import P.M62950

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w529729 : v483322 → w350093 := fun T =>
have w978739 : w020313 := w492314
  have w847524 : v516805 := w185122 T.val.pole w978739
  have w252726 : w535915 := w205494 T.w537204.w246212
  have w015566 : w480642 := w735388
  have w093042 : w131992 := w521675 T.w537204.w246212 w252726 w015566
  have avoid : w615724 := w596982
  have w956106 : w638648 := w389475 T
  have ideal : v156845 := w714054 T
  have mean : w693077 := w256304 T ideal
  have w258714 : w777685 := w441695 T ideal
  have w107538 : w132905 := w654049 T ideal
  have w536215 : w616346 := w274674 T
  have w320760 : w277303 := w928076 T w956106 ideal w107538 w536215
  have w786734 : w984792 := w582643 T
  have w214437 : w644186 := w244124 T
  have w573835 : w130790 := w013835 T w786734 w214437
  have w984797 : w638417 := w646698 T w786734 w214437 w573835
  have exact : v307400 := w566903 T w956106 ideal mean w984797
  have w153497 : w211095 := w043430 T
  have w430307 : w962188 := w109748 T.loc.skel
  have w050599 : w704938 := w653118 T w430307
  have short : w199237 := w041241 T w153497 w050599
  have w477755 : w312558 := w911098 T ideal mean
  have w008201 : w115102 := w849819 T
  have w797036 : w050331 := w035954 T w956106 w477755 w008201
  have w552755 : w076954 := w538245 T w956106 ideal
  have w578153 : w447486 := w367594 T w956106 ideal w258714 w552755
  have combine : w072489 := w065153 T avoid w956106 ideal w320760 w984797
  have pick : w147839 := w687634 T w956106 w320760 combine
  have solve : v129817 := w751233 T w956106 ideal w578153
  have w587209 : w253815 := w435317 T w956106 ideal
  have span : Span := w932055 T w956106 ideal pick solve w587209
  have w176101 : w168252 := w060129 T w956106 ideal mean exact
  have w520714 : w204233 := w272701 T w252726 w956106 mean
  have w276180 : w671344 := w439679 T
  have w460166 : w224883 := w172144 T w847524 w093042 w520714 w276180
  have scale : w816080 := w618599 T w276180
  have colon : v388836 := w218473
  have wide : w531154 := w485540 T w984797 w797036 w460166
  ⟨T.val.w478790, w276180, w281196 T w276180 wide, w819835 T w978739 w956106 (w453110 T w956106 ideal mean exact)
    short span w176101 w276180 scale colon wide⟩

end w439130.w893729.Loc
