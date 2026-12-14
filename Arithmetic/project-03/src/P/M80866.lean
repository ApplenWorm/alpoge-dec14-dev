import P.M87209
import P.M00280
import P.M49303
import P.M87852
import P.M73950
import P.M68838
import P.M72653
import P.M42915
import P.M09976
import P.M59092
import P.M69506
import P.M57074
import P.M14478
import P.M74449
import P.M05264
import P.M08817
import P.M66622
import P.M70984
import P.M53362
import P.M91988
import P.M83589
import P.M58586
import P.M21800
import P.M13087
import P.M88600
import P.M00905
import P.M69610
import P.M62853
import P.M86148
import P.M80057
import P.M74131
import P.M26822
import P.M77908
import P.M84208
import P.M60355
import P.M99271
import P.M63490
import P.M53899
import P.M81472
import P.M73434
import P.M64442

namespace w439130.V.w121505
open w439130.V.v817492 w439130.V.w618655 w439130.V.w052580 w439130.v262029 w439130.v262029.w988133

theorem w650604 : w346391 :=
  have s := w233111.w031787 w620917
  { w620917 := w620917
    bounded := w951798
    parameters := w519636.parameters
    w683356 := w564828.v879065.w166436
    w581994 := One.w465092
    minpoly := w214750.v879065.w590833
    w449595 := v665907.w729029
    quot := s.height
    tangent := w988133.v633830.w557665
    root := s.root }

open w439130.v875870

theorem w401161 : w287559 :=
  have basis := w496060 w021581
  { w683356 := w538559
    dual := w180213 w618598 w060455 w850248.w207820
    w474366 := fun h => h w868899 w618598 w052696
      (w288378 w174698 basis w514467)
      (w748312 (w167469 w057072 w283484 w155768
        w702295 w493588) w174698 basis w025724
        w618598 w514467) }

theorem w619975 (h : w732966) : w597841 ∧ w898902 ∧ w249937 := by
  have atlas := w918162 w934060 w157202 w021581
    (w496060 w021581)
  have poly := w713072 w538559
  have of := w315159 w538559 atlas
    (w346958 (w855691 w673138 w831452) atlas w401161.dual
      w868899) w401161.dual w618598 w052696 poly
    (w295738 w538559 poly w933538) w299733 _ h.2
  have pr := w366590 w538559 (w816490 w538559) w299733
    (w441279 w538559)
  have w771921 := (of _).1 h.1
  exact ⟨w771921, pr.1 w771921⟩

end w439130.V.w121505
