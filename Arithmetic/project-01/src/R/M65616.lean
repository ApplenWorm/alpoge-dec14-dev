import Mathlib
import R.M25534
import R.M97060
import R.M29553
import R.M80962
import R.M10244
import R.M51575
import R.M76172
import R.M14553
import R.M67829
import R.M68970
import R.M77064
import R.M03029
import R.M28606
import R.M88987
import R.M49967
import R.M47355
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w389887

theorem w817765.v412612 {k : Type u} [Field k] {X : Scheme.{u}}
    {d : w389887 X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.w817765 p I m E) : d.w817765 p I' m E' := by
  have hIc : ∀ t : ℕ, d.w152738 I m t = d.w152738 I' m t := fun t =>
    d.w981494 I I' (by rw [d.v161519]; exact hI) m t
  have w131366 : ∀ t : ℕ, d.w512112 E t = d.w512112 E' t := fun t =>
    d.w925147 E E' (by simp only [d.v161519]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.w133838 i hi
  · intro i hi
    rw [← hIc i]
    exact h.w425098 i hi
  · exact h.w402044
  · intro i hi
    rw [← w131366 i]
    exact h.w164846 i hi

end w389887

namespace w027093

theorem w346153 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j] = T.boundary[j])
    (w886106 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    w054639 hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact w174185 hres hno T j hj I₀ E₀ s hpr w636585 w618255 w515234 w886106
  | succ n ih =>
      exact w054639.v639272 (ih (Nat.le_of_succ_le ht)) w766263 hm hV hlift (Nat.lt_of_succ_le ht)

theorem w462160 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j] = T.boundary[j])
    (w886106 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).w817765 T.w011900 I₀ T.mult E₀ := by
  have hlen : (w663906 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    w380489 hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (w346153 hres hno T j hj I₀ E₀ s hpr w766263 hm hV hlift w636585 w618255 w515234 w886106
      (i + 1) hi).w868302 i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (w346153 hres hno T j hj I₀ E₀ s hpr w766263 hm hV hlift w636585 w618255 w515234 w886106
      i (le_of_lt hi)).w819951 w766263 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact w865422 hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (w346153 hres hno T j hj I₀ E₀ s hpr w766263 hm hV hlift w636585 w618255 w515234 w886106
      i (le_of_lt hi)).w288112 hlift hi

theorem w538242 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j] = T.boundary[j])
    (w886106 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (w346153 hres hno T j hj I₀ E₀ s hpr w766263 hm hV hlift w636585 w618255 w515234 w886106
    t ht).w120385 ht

private theorem w263610 (T : w933046.{u}) :
    w411859 T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem w394138
    (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) (hV : T.v225906) [AlgebraicGeometry.IsNoetherian T.scheme]
    (w661588 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (w880133 : w411115 T j hj = ⊤)
    (w338228 : (w838976 T j hj).v225906)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.w921582
  have := hV.smooth
  have w340201 : w207566 T = T.boundary := w367353 T
  have w547959 : w411859 T = T.ideal := w263610 T
  have w618255 : j < (w207566 T).length := by rw [w340201]; exact hj
  have w636585 : w059955 T.w011900 (w207566 T) := by rw [w340201]; exact hV.w240350
  have w413184 : ∀ h : j < (w207566 T).length,
      (w207566 T)[j]'h = T.boundary[j] := by
    rw [w340201]
    intro _
    rfl
  have w034147 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have w886106 : List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j)
      = (w207566 T).eraseIdx j := by
    rw [w340201, ← w034147, List.take_length]
  have w185738 : w308203 T.base T.w011900 (w411859 T) T.mult := by
    rw [w547959]; exact w766263
  have main := w462160 hres hno T j hj (w411859 T) (w207566 T) s hpr
    w185738 hV.one_le_mult w338228 hlift w636585 w618255 (w413184 w618255) w886106
  exact w389887.w817765.v412612 (by simp only [w547959]) (by simp only [w340201]) main

theorem w970638
    (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) (hV : T.v225906) [AlgebraicGeometry.IsNoetherian T.scheme]
    (w661588 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (w880133 : w411115 T j hj = ⊤)
    (w338228 : (w838976 T j hj).v225906)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) (ht : t ≤ s.length) :
    ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
        T.ideal T.mult t).comap
      (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.w921582
  have := hV.smooth
  have w340201 : w207566 T = T.boundary := w367353 T
  have w547959 : w411859 T = T.ideal := w263610 T
  have w618255 : j < (w207566 T).length := by rw [w340201]; exact hj
  have w636585 : w059955 T.w011900 (w207566 T) := by rw [w340201]; exact hV.w240350
  have w413184 : ∀ h : j < (w207566 T).length,
      (w207566 T)[j]'h = T.boundary[j] := by
    rw [w340201]
    intro _
    rfl
  have w034147 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have w886106 : List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j)
      = (w207566 T).eraseIdx j := by
    rw [w340201, ← w034147, List.take_length]
  have w185738 : w308203 T.base T.w011900 (w411859 T) T.mult := by
    rw [w547959]; exact w766263
  have main := w538242 hres hno T j hj (w411859 T) (w207566 T) s hpr
    w185738 hV.one_le_mult w338228 hlift w636585 w618255 (w413184 w618255) w886106 t ht
  have hc := w389887.w981494
    (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr)
    (w411859 T) T.ideal (by simp only [w547959]) T.mult t
  rw [← hc]
  exact main

end w027093

end w947660

end
