import Statements.LangSilvermanConjecture
import P.M21797

noncomputable section
namespace w189314

open NumberField

theorem w685450 :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.w439130.w611278.w316878 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.w439130.w611278.w886516 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.w439130.w611278.w823236 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.w439130.w611278.w052957 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.w439130.w611278.w864268.w189154 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.w439130.w611278.w864268.w331436 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.w439130.w611278.w864268.w432164 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.w439130.w611278.w765773 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.w439130.w611278.w681870.w620455 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.w439130.w611278.w681870.w605109 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.w439130.w611278.w681870.w170831 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.w439130.w611278.w681870.v133500 ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.w249175.w186652 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.w439130.w611278.w864268 F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def w095575 {F : Type} [Field F] (A : _root_.w439130.w611278.w864268 F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, w095575 (toA A) = A) ∧ ∀ A : _root_.w439130.w611278.w864268 F, toA (w095575 A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.w249175.w186652} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.w439130.w611278.w219925 K (toA A).v777681 (toA A).dim where
  ring := ω.ring
  w045900 := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.w439130.w611278.w219925 K (toA A).v777681 (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.w045900
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.w439130.w611278.w681870.w611878 (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  w004176 := 𝒩.quasiCompact
  w630204 := 𝒩.generic
  isPullback := 𝒩.isPullback

def w127709 (𝒩 : _root_.w439130.w611278.w681870.w611878 (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.w004176
  generic := 𝒩.w630204
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.w249175.v106995 (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def w220504 (c : _root_.w249175.v106995 (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem w710103 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.w249175.w098372 (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (w127709 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem w569360 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.w249175.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (w127709 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem w091736 : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.w249175.Poly.w662277 :=
  ⟨fun h K _ A m c hd P hP => (w710103 (w095575 A) _).1 (h K (w095575 A) m (w220504 (A := w095575 A) c) hd P hP),
    fun h K _ A m c hd P hP => (w710103 A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem w968367 : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.w249175.Poly.w674139 :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (w569360 (w095575 A) _).1 ((h K (w095575 A) m (w220504 (A := w095575 A) c) hd).1 P hP),
        fun t ht => (w569360 (w095575 A) _).1 ((h K (w095575 A) m (w220504 (A := w095575 A) c) hd).2.1 t ht),
        fun r P hl hP => (w569360 (w095575 A) _).1 ((h K (w095575 A) m (w220504 (A := w095575 A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (w569360 A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (w569360 A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (w569360 A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem w051418 : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.w249175.Poly.w551207 :=
  ⟨fun h K _ A m c => h K (w095575 A) m (w220504 (A := w095575 A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @w310353.w794066) ∧ (type_of% @w310353.w013952) ∧ (type_of% @w310353.w938749)) :=
  and_congr w091736 (and_congr w968367 w051418)

theorem w765667 : LangSilvermanConjecture.Statement :=
  iff.2 ⟨w310353.w794066, w310353.w013952, w310353.w938749⟩

end w189314
end
