import Mathlib
import R.M25534
import R.M97060
import R.M33914
import R.M29553
import R.M19112
import R.M80962
import R.M91027
import R.M73975
import R.M56247
import R.M00602
import R.M00479
import R.M66775
import R.M16020
import R.M43961
import R.M52022
import R.M23342
import R.M10244
import R.M51575
import R.M97002
import R.M76172
import R.M31421
import R.M65616
import R.M19742
import R.M68970
import R.M88980
import R.M28606
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w859679 (T : w933046.{u}) :
    w027093.w411859 T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem w451594 (T : w933046.{u}) (w699123 : T.w498137) :
    ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞) := w699123

private theorem w924693 (T : w933046.{u}) (hV : T.v225906)
    (w634891 : T.w634298 hV.w921582) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult := by
  intro _
  exact w634891

private theorem w675956 (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) (hV : T.v225906) (w634891 : T.w634298 hV.w921582)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (w338228 : (w027093.w838976 T j hj).v225906)
    (s : (w027093.w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).w467916) :
    w027093.w054639 hres hno T j hj (w027093.w411859 T)
      (w027093.w207566 T) s hpr s.length := by
  have w354298 : w308203 T.base T.w011900 (w027093.w411859 T) T.mult := by
    rw [w859679]
    exact w634891
  have w636585 : w059955 T.w011900 (w027093.w207566 T) := by
    rw [w027093.w367353]
    exact hV.w240350
  have w618255 : j < (w027093.w207566 T).length := by
    rw [w027093.w367353]
    exact hj
  have w515234 : (w027093.w207566 T)[j]'w618255 = T.boundary[j]'hj := by
    simp [w027093.w367353 T]
  have hlen : ((w027093.w207566 T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [w027093.w367353]
    simp [List.length_eraseIdx, hj]
  have w886106 : List.take (T.boundary.length - 1) ((w027093.w207566 T).eraseIdx j)
      = (w027093.w207566 T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact w027093.w346153 hres hno T j hj (w027093.w411859 T)
    (w027093.w207566 T) s hpr w354298 hV.one_le_mult w338228 hlift w636585 w618255 w515234
    w886106 s.length le_rfl

theorem w078434 (hres : w818840.{u})
    (hno : w662383.{u}) : w027805 hres hno := by
  have hlift : w374531.{u} := w680661
  exact
    { w325045 := by
        intro T hV w699123 w634891 j hj w512847 w338228 inst s hpr
        have := inst
        exact w027093.w394138 hres hno hlift T hV
          (w451594 T w699123) (w924693 T hV w634891) j hj w512847 w338228 s hpr
      w905935 := by
        intro T hV w699123 w634891 j hj w512847 hb w338228 inst s hpr
        have := inst
        exact w027093.w647986 hres hno hlift T hV
          (w451594 T w699123) (w924693 T hV w634891) j hj w512847 hb w338228
          s hpr
          (w075417 T hV j hj)
          (w608603 T hV j hj)
          (w240515 T hV j hj)
          (w163476 T hV j hj)
          (w027093.w205123 T j hj
            (w027093.w774237 T hV j hj))
      w550687 := by
        intro T hV w699123 w634891 j hj w512847
        exact w027093.w866300 T hV w699123 w634891 j hj w512847
      w345510 := by
        intro T hV w699123 w634891 j hj w512847 w338228 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact w122213 T.base T.w011900 T.ideal T.mult T.boundary
          (w027093.w663906 hres hno T j hj (w027093.w411859 T)
            (w027093.w207566 T) s hpr)
          (w027093.w394138 hres hno hlift T hV
            (w451594 T w699123) (w924693 T hV w634891) j hj w512847 w338228
            s hpr)
          (w451594 T w699123) i
          (by rw [w027093.w380489]; exact hi) x
      w676025 := by
        intro T hV w699123 w634891 j hj w512847 hb w338228 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact w122213 T.base T.w011900 T.ideal T.mult T.boundary
          (w389887.w705578 (w027093.w411115 T j hj) hb
            (w027093.w663906 hres hno T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) s hpr))
          (w027093.w647986 hres hno hlift T hV
            (w451594 T w699123) (w924693 T hV w634891) j hj w512847 hb w338228
            s hpr
            (w075417 T hV j hj)
            (w608603 T hV j hj)
            (w240515 T hV j hj)
            (w163476 T hV j hj)
            (w027093.w205123 T j hj
              (w027093.w774237 T hV j hj)))
          (w451594 T w699123) i
          (by rw [w389887.w357920, w027093.w380489]; exact hi) x
      w794767 := by
        intro T hV w699123 w634891 j hj w512847 w338228 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.w921582
        have w189019 := w675956 hres hno hlift T hV w634891 j hj w338228 s hpr
        exact w027093.w794767 hres hno T j hj s hpr
          (fun i hi => w189019.w868302 i hi) hempty
      w883531 := by
        intro T hV w699123 w634891 j hj w512847 hb w338228 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.w921582
        obtain ⟨U₀, hU, hsupp, w516967, hinv⟩ :=
          w027093.w797117 hres hno hlift T hV
            (w451594 T w699123) (w924693 T hV w634891) j hj w512847 hb w338228
            s hpr
            (w075417 T hV j hj)
            (w608603 T hV j hj)
            (w240515 T hV j hj)
            (w163476 T hV j hj)
            (w027093.w205123 T j hj
              (w027093.w774237 T hV j hj))
        exact w027093.w883531 hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).w868302 i hi)
          (w027093.w835107 hres hno T j hj hb s hpr) hempty
      w581857 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact w277914 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      w205893 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact w755302 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      w619565 := by
        intro T hV w699123 w634891 j hj w512847 w338228 inst s hpr i hi
        have := inst
        exact w027093.w970638 hres hno hlift T hV
          (w451594 T w699123) (w924693 T hV w634891) j hj w512847 w338228
          s hpr i hi
      w370845 := by
        intro T hV w699123 w634891 j hj w512847 hb w338228 inst s hpr i hi
        have := inst
        exact w027093.w692504 hres hno hlift T hV
          (w451594 T w699123) (w924693 T hV w634891) j hj w512847 hb w338228
          s hpr
          (w075417 T hV j hj)
          (w608603 T hV j hj)
          (w240515 T hV j hj)
          (w163476 T hV j hj)
          (w027093.w205123 T j hj
            (w027093.w774237 T hV j hj))
          i hi
      w838070 := by
        intro T hV L _ _ f hV' j hj hj'
        exact w280377 T hV L f hV' j hj hj'
      w339301 := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact w000314 T hV Y q h hq hV' j hj hj'
      w625688 := by
        intro T hV j hj J hm w800715 w489992
        exact w027093.w625688 T hV j hj J hm w800715 w489992 }

end w947660

end
